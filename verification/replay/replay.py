"""Inspect the recorded inputs or run the official Comparator on the recorded exports."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
VERIFY = HERE.parent


def read(path):
    return json.loads(path.read_bytes())


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inputs():
    pins = read(HERE / "pins.json")
    receipt = read(VERIFY / "final-93.json")
    for name, expected in pins["inputs_sha256"].items():
        check(digest(HERE / name) == expected, f"Changed replay input: {name}")
    check(digest(VERIFY / "ExportProject.lean") == pins["exporter_source_sha256"], "Changed exporter")
    selection = read(HERE / "selection-inputs.json")
    for key, name in (("module_names_sha256", "modules.txt"), ("required_roots_sha256", "required-roots.ndjson")):
        check(selection[key] == pins["inputs_sha256"][name], f"Historical selection differs: {name}")
    check(selection["export_program_sha256"] == pins["exporter_source_sha256"], "Historical exporter differs")
    check(selection["challenge_sha256"] == receipt["challenge_sha256"], "Historical challenge differs")
    modules = (HERE / "modules.txt").read_text().splitlines()
    check(len(modules) == len(set(modules)) == receipt["cold_build"]["modules"], "Module roster mismatch")
    for module in modules:
        path = VERIFY.parent / "lean" / Path(*module.split(".")).with_suffix(".lean")
        check(path.is_file(), f"Missing module: {module}")
    components = [json.loads(line) for line in (HERE / "required-roots.ndjson").read_bytes().splitlines()]
    roots = {tuple(name) for name in components}
    check(len(roots) == len(components) == 276, "Extra-root inventory mismatch")
    config = read(HERE / "comparator.json")
    target_bytes = gzip.decompress((HERE / "roots.json.gz").read_bytes())
    check(hashlib.sha256(target_bytes).hexdigest() == pins["uncompressed_target_records_sha256"],
          "Historical target-record bytes differ")
    targets = json.loads(target_bytes)
    names = [row["name"] for row in targets]
    public = read(VERIFY / "frozen-targets-93.json")
    check(len(names) == len(set(names)) == receipt["frozen_interfaces"], "Target count mismatch")
    check(names == [r["name"] for r in public["targets"]] == config["theorem_names"]
          == receipt["original_official_run"]["compared_targets"], "Target order mismatch")
    for row in targets:
        for key in ("name", "witness"):
            check(tuple(row[key].split(".")) in roots, f"Missing {key}: {row[key]}")
    check(sorted(config["permitted_axioms"]) == sorted(receipt["allowed_axioms"]), "Axiom mismatch")
    check(config["definition_names"] == [], "Unexpected Comparator definition target")
    args = read(HERE / "challenge-arguments.json")
    plan = read(HERE / "challenge/replay-inputs.json")
    check(args == [plan["challenge_module"], "--", *plan["export_names"]], "Challenge command mismatch")
    check(plan["challenge_sha256"] == receipt["challenge_sha256"], "Challenge plan digest mismatch")
    check(args[:6] == [config["challenge_module"], "--", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
          and args[6:6 + len(names)] == names, "Challenge export roots differ")
    for role in ("challenge", "solution"):
        check(pins[role + "_sha256"] == receipt[role + "_sha256"], f"Wrong {role} digest")
    return pins, config


def relocate(config, bin_dir):
    for command in config["external_kernels"].values():
        program = command[0]
        check(Path(program).name == program, f"Expected a binary basename: {program}")
        command[0] = str(bin_dir / program)
    return (json.dumps(config, ensure_ascii=False, indent=2) + "\n").replace("\n", "\r\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("check")
    config_cmd = modes.add_parser("config", help="write an executable-path-specific JSON to a new file")
    config_cmd.add_argument("bin_dir", type=PurePosixPath, help="absolute binary directory on the Linux host")
    config_cmd.add_argument("output", type=Path)
    solution_cmd = modes.add_parser("solution", help="export the compiled Lake library into a fresh directory")
    solution_cmd.add_argument("output_dir", type=Path)
    compare = modes.add_parser("compare", help="verify both export hashes and invoke the original sandbox on Linux")
    compare.add_argument("runtime", type=Path, help="extracted Linux Lean distribution")
    compare.add_argument("challenge", type=Path)
    compare.add_argument("solution", type=Path)
    args = parser.parse_args()
    pins, config = inputs()
    if args.mode == "check":
        print("1,134 modules, 276 explicit roots, 93 ordered targets, three permitted axioms: OK")
        return 0
    if args.mode == "config":
        check(args.bin_dir.is_absolute(), "Use an absolute Linux binary directory")
        encoded = relocate(config, args.bin_dir)
        with args.output.open("xb") as out:
            out.write(encoded)
        return 0
    if args.mode == "solution":
        output = args.output_dir.resolve()
        output.mkdir(parents=True, exist_ok=False)
        inventory = output / "project-inventory.ndjson"
        partial = output / "solution.pending.ndjson"
        command = ["lake", "env", "lean", "--trust=0", "--run", VERIFY / "ExportProject.lean",
                   HERE / "modules.txt", HERE / "required-roots.ndjson", inventory]
        with partial.open("xb") as out:
            subprocess.run(command, cwd=VERIFY.parent / "lean", stdout=out, check=True)
        check(digest(partial) == pins["solution_sha256"], f"Different solution export: {partial}")
        partial.rename(output / "solution.ndjson")
        return 0
    runtime = args.runtime.resolve(strict=True)
    challenge = args.challenge.resolve(strict=True)
    solution = args.solution.resolve(strict=True)
    for path, expected in ((challenge, pins["challenge_sha256"]), (solution, pins["solution_sha256"])):
        check(digest(path) == expected, f"Different export: {path}")
    for rel, expected in pins["linux_files"].items():
        check(digest(runtime / rel) == expected, f"Different runtime file: {rel}")
    with tempfile.TemporaryDirectory(prefix="pion-comparator-") as work:
        config_path = Path(work).resolve() / "comparator.json"
        config_path.write_bytes(relocate(config, runtime / "bin"))
        command = ["/bin/bash", HERE / "outer_sandbox.sh", runtime, config_path.parent,
                   challenge, solution, config_path, "--", runtime / "bin/lake", "comparator",
                   f"--config={config_path}", f"--challenge-from-export={challenge}",
                   f"--solution-from-export={solution}"]
        return subprocess.run(command).returncode


if __name__ == "__main__":
    raise SystemExit(main())
