# Exact CAS replay for the complete manuscript

The coverage table uses the arXiv source `main.tex` (SHA-256 `dc54890095ebfacf618d6dd2786432b8df3909dc056cc5efbcf78c76a14cfdb2`), obtained by removing comments from the bound manuscript. The archived run records retain the filename `manuscript_section_revised.tex` and the hashes of the versions they used. The checks compare rational values, Laurent coefficients, or canonical polynomial coefficients on common inputs. The coverage table gives the manuscript line numbers, normalizations, and domains. The filenames and commands retain the `round8` prefix from the recorded calculations. [Calculation coverage](round8-coverage.md)

Use Python 3.11 or later, SymPy, and a licensed Wolfram Engine with `wolframscript` on PATH. The recorded run used Python 3.13.5, SymPy 1.14.0, and Wolfram Engine 15.0.1. Run the command from the repository root with a new output directory.

```text
python -B -X utf8 cas/replay.py all --output ./round8-cas-run
```

To run an individual check, replace `all` with `appendix-a`, `pfaffian`, `residues`, `conversion`, `soft-shift`, `assembly`, `check22-domains`, or `elementary`. The replay verifies the SHA-256 of the executable files and saved numerical evidence. It writes both systems' results, standard output, exit status, and a short receipt to the selected directory. The original Python scripts also write their outputs inside that directory. Exact values are represented as rational strings. Polynomial coefficients start with the constant term except where the archived Wolfram output specifies its own notation.

| Check | Calculation and results |
|---|---|
| `appendix-a` | The original Python calculations agree with the Wolfram dense-matrix recursion on 447 records. They cover odd-multiplicity amplitudes, the weighted Cayley expansion, four-point values, scaling, 66 paths that soften a momentum-copy leg, denominators, poles, and the exact examples W1/W3/W4. [Exact results](round8-appendix-a.json) |
| `pfaffian` | The check compares first-row expansion with skew-symmetric elimination. Its review records kernel vectors, deletion choices, matrices, minors, and the different sample domains. [Pfaffian review](check23-reviewed.md) · [Exact results](check23-reviewed.json) |
| `residues` | The check compares 67 residues in Eq. (A.7) with products of two lower-point trees. The value is nonzero in 28 cases. [Exact results](round8-residues.json) |
| `conversion` | The check compares the symbolic numerator, denominator, and cross-multiplied residual of Eq. (3.52), together with 12 embedded points. The numerator coefficient is −1, the denominator coefficient is 2, and the residual is 0. [Exact results](round8-conversion.json) |
| `soft-shift` | The check covers four-dimensional kinematic paths, Gram minors, the shifted polynomial, remainders at soft points, and the 530 channel values in example W2. [Exact results](round8-soft-shift.json) |
| `assembly` | The check compares 243 projected tree values and 14 Cayley tree values, together with the ranks of linear constraints along the soft path and on the soft face. [Exact results](round8-assembly.json) |
| `check22-domains` | The check covers the original 11 paths and an additional four-point single-channel path. It compares both trees and the phase-adjusted difference as rational functions, extracts the Laurent coefficients from the original calculation, and verifies the endpoint domains. [Exact results](round8-check22-domains.json) |
| `elementary` | The check compares the same Wolfram driver's output against the archived exact values for identities I1–I7. The result filename retains its original `batch3` prefix. [Archived results](batch3-elementary.json) |

`frozen/` contains the original Python scripts and their saved JSON outputs. `inputs/` contains the matrices, kinematic tables, and selected original outputs used in the replay. `wolfram/` contains the native drivers used for the recorded run. The Python entry point adjusts paths so that the calculation can run in its own directory. These checks apply to the listed values, paths, and explicit algebraic expressions. The manuscript and its Lean concordance give the proofs at arbitrary multiplicity.
