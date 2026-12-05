# Exporting the mathematical library for kernel replay

The [93-target release replay](replay/README.md) includes the module roster, explicit roots, challenge sources and Comparator settings used for the published verification record.

Run the exporter with the pinned compiler in a Lake environment containing the compiled library. The module file has one project module name per line. Include the complete roster of project modules. The extra-roots file has one Lean name per line as a JSON array, with string and numeric name components preserved. For the theorem on the projection at regular points, the entry is `["PionProjection","regularContract"]`. Supply any standard primitive roots required by the Comparator configuration alongside the theorem roots.

~~~~sh
lake env lean --trust=0 --run ../verification/ExportProject.lean modules.txt required-roots.ndjson project-inventory.ndjson > solution.ndjson
~~~~

Run this command from the Lean project directory. Capture standard output directly as bytes in the solution NDJSON and record its SHA-256. The inventory goes to the separate path in the final argument. Lean can generate a partial implementation companion for a total recursive definition. The exporter selects every safe, total project declaration, including its private proofs. LeanExport follows dependencies from those roots. An explicitly requested unsafe or partial root is an error.

The following small regression test compiles a total function defined by well-founded recursion and a theorem about it. It checks the mathematical declarations in the export, locates the compiler-generated partial companion in the inventory, and exercises rejection of explicitly requested partial and unsafe roots. From the repository root, use the pinned Lean executable and Python 3.11 or later.

~~~~text
python verification/check_selection.py --driver verification/ExportProject.lean --lean /path/to/pinned/lean
~~~~

For a release, compare the export with the theorem statements specified independently before checking. Run all six native checkers on the same complete export, and record its SHA-256 and each checker's result, including any run that ends without a verdict. The small test covers export selection. The full replay checks the proofs.
