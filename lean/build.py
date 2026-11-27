"""Verify the pinned source bytes and build the main Lean library with Lake."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
LEAN = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
TARGET = "FlavorSingletCollinearPions"


def read(path):
    return json.loads((HERE / path).read_bytes())


def verify_sources():
    scalar = read("source-manifest.json")
    split = scalar["derived_contract_module"]
    pinned = {row["path"]: row["sha256"] for row in scalar["historical_modules"]}
    pinned[split["path"]] = split["selected_module_sha256"]
    facade = scalar["facade"]
    if (HERE / "dr-source-manifest.json").is_file():
        dr = read("dr-source-manifest.json")
        facade = dr["facade"]
        for row in dr["project_modules_in_topological_order"]:
            path = row["path"]
            if path in pinned and pinned[path] != row["sha256"]:
                raise ValueError(f"Conflicting source pins for {path}")
            pinned[path] = row["sha256"]
    projection = read("pion-projection-manifest.json")
    if projection["previous_facade_sha256"] != facade["sha256"]:
        raise ValueError("The pion projection does not extend the recorded DR facade")
    for path, expected in projection["sources"].items():
        if path in pinned:
            raise ValueError(f"Unexpected source overlap with the previous library: {path}")
        pinned[path] = expected
    facade = projection["facade"]
    migration = read("migration-manifest.json")
    if migration["facade"]["previous_sha256"] != facade["sha256"]:
        raise ValueError("The migration does not extend the recorded projection facade")
    for row in migration["modules"].values():
        path = row["path"]
        if pinned.get(path) != row["previous_sha256"]:
            raise ValueError(f"Unexpected migration predecessor at {path}")
        pinned[path] = row["sha256"]
    facade = migration["facade"]
    double_soft = read("double-soft-manifest.json")
    next_facade = double_soft["facade"]
    if (next_facade["path"] != facade["path"] or
            next_facade["previous_sha256"] != facade["sha256"]):
        raise ValueError("The double-soft package does not extend the recorded migration facade")
    if double_soft["modules"].get("YMEYM/DoubleSoftContract.lean") != double_soft["frozen_statement_sha256"]:
        raise ValueError("The double-soft contract does not match the frozen statement pin")
    for path, expected in double_soft["modules"].items():
        if path == next_facade["path"] or path in pinned:
            raise ValueError(f"Unexpected source overlap with the previous library: {path}")
        pinned[path] = expected
    facade = next_facade
    if (HERE / "batch2-manifest.json").is_file():
        batch = read("batch2-manifest.json")
        successor = batch["facade"]
        if successor["path"] != facade["path"] or successor["previous_sha256"] != facade["sha256"]:
            raise ValueError("The batch-2 import does not extend the double-soft import")
        for path, expected in batch["modules"].items():
            if path in pinned or path == facade["path"]:
                raise ValueError(f"Unexpected batch-2 source overlap at {path}")
            pinned[path] = expected
        facade = successor
    round8 = read("round8-manifest.json")
    successor = round8["facade"]
    if successor["path"] != facade["path"] or successor["previous_sha256"] != facade["sha256"]:
        raise ValueError("Round eight does not extend the recorded batch-two library")
    for name, row in round8["modules"].items():
        path = row["path"]
        if path in pinned or path == successor["path"]:
            raise ValueError(f"Round-eight module overlaps its predecessor: {name}")
        pinned[path] = row["source_sha256"]
    facade = successor
    pinned[facade["path"]] = facade["sha256"]
    for path, expected in pinned.items():
        if sha256((HERE / path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Source SHA-256 mismatch at {path}")
    return len(pinned)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true", help="Verify source bytes and pins without starting Lake")
    args = parser.parse_args()
    manifest = read("lake-manifest.json")
    mathlib = next(row for row in manifest["packages"] if row["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB:
        raise ValueError("The Mathlib pin differs from the manuscript project")
    if (HERE / "lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.35.0-rc3":
        raise ValueError("Lean toolchain pin differs from the manuscript project")
    print(f"Verified {verify_sources()} Lean source files", flush=True)
    if args.verify_only:
        return
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True).strip()
    if LEAN not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    subprocess.run(["lake", "build", TARGET], cwd=HERE, check=True)


if __name__ == "__main__":
    main()
