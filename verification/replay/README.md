# Replay the 93-target comparison

The release compared two Lean exports: one built against the frozen statements and one built from the complete proof library. The two exports have different roots. Python 3.11 or later can check both root lists against the [release receipt](../final-93.json) before you build either export. Run the following commands from the repository root.

```sh
python verification/replay/replay.py check
```

| Input | Use |
| --- | --- |
| `modules.txt` | Original ordered list of all 1,134 library modules. The solution exporter selects their safe, total declarations. |
| `required-roots.ndjson` | The 276 additional Lean names supplied to the solution exporter, including the compared statements, their witnesses and kernel primitives. Each line preserves the string and numeric components of one Lean name. |
| `selection-inputs.json` | Contemporaneous hashes for the module list, extra roots, exporter, challenge and cold-build receipt. |
| `roots.json.gz` and `challenge-arguments.json` | The compressed original JSON records of all 93 Lean statements and witnesses, and the ordered arguments to the separate challenge exporter. The input check also verifies the uncompressed bytes. |
| `comparator.json` | The 93 theorem names, permitted axioms and kernel arguments. Five executable paths use basenames so that readers can use their own installation directory. |
| `pins.json` | Input and export digests, original configuration digest, Linux release URL and runtime file digests. |

## Generate the exports

Build the [pinned library](../../lean/build.py), then export its declarations. The second command writes the solution and a declaration inventory into a new directory. It checks the SHA-256 before naming the file `solution.ndjson`.

```sh
python lean/build.py
python verification/replay/replay.py solution replay-output/solution
```

Build the other input using the [frozen challenge sources and instructions](challenge/README.md). The challenge has its own wrapper and its own version of the hidden-zero statements. The argument order for its exporter is recorded in `challenge-arguments.json`.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| Challenge | 1,846,562,758 | `01059e3cf94c5ca04fd95d26d28ae9005d3d3551990b3497e7e30de88c9e355c` |
| Solution | 2,111,797,097 | `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2` |

## Run the official Comparator

On Linux with bubblewrap available, extract the Lean distribution identified in `pins.json`. Pass its root directory and both exports to the launcher. The launcher checks the exports and runtime files, resolves the five executable paths and invokes the official Lake command inside the original outer sandbox. Lake supplies the default Lean checker. The exit status is the subprocess exit status.

```sh
python verification/replay/replay.py compare /path/to/lean-4.35.0-rc3-linux \
    /path/to/challenge.ndjson replay-output/solution/solution.ndjson
```

Both recorded Comparator attempts used the same configuration, SHA-256 `b58e6082e10e08f079ffbd17c4f623b09b177fa1dd24aeab5acd742674ee5df8`. Restoring the original executable directory to the five basenames reproduces these bytes. To inspect the configuration for a different installation, run `python verification/replay/replay.py config /absolute/path/to/bin local-comparator.json`.

The historical comparison found zero type differences across 93 targets. Five checkers accepted the complete solution. Nanoda exhausted memory and returned no verdict. The [release receipt](../final-93.json) records the CLI and checker outcomes separately.
