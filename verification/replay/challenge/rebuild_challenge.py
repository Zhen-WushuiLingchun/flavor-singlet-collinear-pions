"""Elaborate the frozen challenge and replay its original LeanExport selection."""

import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def read_json(path):
    return json.loads(path.read_bytes())


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def module_file(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def check_inputs(repo, plan):
    project = repo / "lean"
    manifest = project / "lake-manifest.json"
    if sha256(manifest) != plan["lake_manifest_sha256"]:
        raise ValueError("The Lake manifest differs from the frozen challenge input.")
    subprocess.run([sys.executable, "-B", str(project / "build.py"), "--verify-only"],
                   check=True, stdout=sys.stderr)

    comparison = read_json(repo / "verification" / "frozen-targets-93.json")
    target_names = [entry["name"] for entry in comparison["targets"]]
    start = plan["comparison_root_start"]
    count = plan["theorem_count"]
    names = plan["export_names"]
    if (comparison["count"] != count or len(target_names) != count
            or comparison["challenge_sha256"] != plan["challenge_sha256"]
            or target_names != names[start:start + count] or len(names) != len(set(names))):
        raise ValueError("The reviewed theorem order differs from the export selection.")
    for row in plan["compile_order"]:
        relative = module_file(row["module"], ".lean")
        base = {"library": project, "overlay": HERE / "overlay"}[row["source"]]
        if sha256(base / relative) != row["sha256"]:
            raise ValueError(f"Frozen challenge source differs: {row['module']}")
    for row in plan["inherited_roots"]:
        if sha256(project / module_file(row["module"], ".lean")) != row["source_sha256"]:
            raise ValueError(f"Historical imported source differs: {row['module']}")


def resolve_tools(project, plan):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=project, text=True).strip()
    suffix = ".exe" if sys.platform == "win32" else ""
    compiler = Path(prefix) / "bin" / ("lean" + suffix)
    exporter = compiler.with_name("leanexport" + suffix)
    version = subprocess.check_output([compiler, "--version"], cwd=project, text=True).strip()
    if plan["lean_revision"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    if not exporter.is_file():
        raise FileNotFoundError("The pinned Lean distribution must supply leanexport.")
    return compiler, exporter, version


def prepare_object_view(work, plan, dependencies):
    project_root = next((path for path in dependencies
                         if (path / "FlavorSingletCollinearPions.olean").is_file()), None)
    if project_root is None:
        raise ValueError("LEAN_PATH must contain the compiled companion library.")

    # Lean resolves a top-level module prefix against a single path entry.
    # Link the library into the view so the replacement files share those prefixes.
    object_root = work / "objects"
    replaced = {row["module"] for row in plan["compile_order"]}
    replaced.add("YMEYM.Round8ReleaseTargets")
    for existing in project_root.rglob("*"):
        if not existing.is_file() or not (".olean" in existing.suffixes or existing.suffix in {".ilean", ".ir"}):
            continue
        relative = existing.relative_to(project_root)
        module = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
        if module in replaced:
            continue
        linked = object_root / relative
        linked.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(existing, linked)
        except OSError:
            try:
                linked.symlink_to(existing)
            except OSError as error:
                raise OSError("Place --work on a filesystem that can link to the compiled library.") from error

    inherited_matches = sum(
        sha256(project_root / module_file(row["module"], ".olean")) == row["historical_object_sha256"]
        for row in plan["inherited_roots"]
    )
    external = [path for path in dependencies if path != project_root]
    return object_root, external, inherited_matches


def build_challenge(project, work, compiler, plan, dependencies):
    work.mkdir(parents=True, exist_ok=False)
    source_root = work / "source"
    object_root, external, inherited_matches = prepare_object_view(work, plan, dependencies)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [object_root, *external])),
               LEAN_ABORT_ON_PANIC="1")
    env.pop("LEAN_SRC_PATH", None)

    matches = 0
    for row in plan["compile_order"]:
        module = row["module"]
        relative = module_file(module, ".lean")
        base = {"library": project, "overlay": HERE / "overlay"}[row["source"]]
        source = source_root / relative
        obj = object_root / module_file(module, ".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(base / relative, source)
        if sha256(source) != row["sha256"]:
            raise ValueError(f"Staged frozen source differs: {module}")
        print(f"Elaborating {module}", file=sys.stderr, flush=True)
        command = [compiler, *plan["compile_options"], "-R", source_root, "-o", obj, source]
        subprocess.run(command, cwd=work, env=env, check=True, stdout=sys.stderr)
        matches += sha256(obj) == row["historical_object_sha256"]
    return env, matches, inherited_matches


def export_challenge(exporter, plan, env, work, output):
    pending = None
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        if output.exists():
            raise FileExistsError(output)
        pending = output.with_name(output.name + ".partial")

    digest = hashlib.sha256()
    size = 0
    print(f"Exporting {len(plan['export_names'])} roots", file=sys.stderr, flush=True)
    command = [exporter, plan["challenge_module"], "--", *plan["export_names"]]
    with (pending.open("xb") if pending else nullcontext()) as sink:
        with subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE) as proc:
            for block in iter(lambda: proc.stdout.read(1024 * 1024), b""):
                digest.update(block)
                size += len(block)
                if sink is not None:
                    sink.write(block)
            if proc.wait() != 0:
                raise ValueError(f"leanexport exited with status {proc.returncode}")

    actual = digest.hexdigest()
    matched = actual == plan["challenge_sha256"] and size == plan["challenge_bytes"]
    if matched and pending is not None:
        if output.exists():
            raise FileExistsError(output)
        pending.replace(output)
    return actual, size, matched


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="Companion repository root")
    parser.add_argument("--work", type=Path, help="Fresh directory for the eight challenge modules")
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--check-only", action="store_true", help="Validate the recorded source inputs")
    modes.add_argument("--hash-only", action="store_true", help="Stream the export through SHA-256")
    modes.add_argument("--output", type=Path, help="Write the matching challenge NDJSON to this path")
    args = parser.parse_args()

    repo = args.repo.resolve()
    plan = read_json(HERE / "replay-inputs.json")
    check_inputs(repo, plan)
    if args.check_only:
        print(f"Verified {plan['theorem_count']} comparison names and all frozen challenge sources")
        return
    if not args.work:
        parser.error("--work is required for a rebuild")
    path_entries = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    dependencies = [Path(path).resolve() for path in path_entries if path and Path(path).is_dir()]
    if not dependencies:
        parser.error("Run in the built Lake environment or supply the existing Lean object roots in LEAN_PATH")

    compiler, exporter, version = resolve_tools(repo / "lean", plan)
    work = args.work.resolve()
    output = args.output.resolve() if args.output else None
    env, matches, inherited_matches = build_challenge(repo / "lean", work, compiler, plan, dependencies)
    actual, size, matched = export_challenge(exporter, plan, env, work, output)
    print(json.dumps({
        "challenge_sha256": actual,
        "challenge_bytes": size,
        "historical_export_matched": matched,
        "frozen_object_count": len(plan["compile_order"]),
        "matching_historical_object_hashes": matches,
        "inherited_object_count": len(plan["inherited_roots"]),
        "matching_historical_inherited_hashes": inherited_matches,
        "compiler_version": version,
        "compiler_sha256": sha256(compiler),
        "exporter_sha256": sha256(exporter),
    }, indent=2))
    if not matched:
        raise SystemExit("The export differs from the archived historical digest.")


if __name__ == "__main__":
    main()
