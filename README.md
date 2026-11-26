# Flavor-singlet collinear pions

This repository accompanies the scalar manuscript revision prepared before the hidden-zero section. It contains Lean sources for the checked scalar interfaces and exact SymPy and Wolfram Language calculations tied to the manuscript equation labels.

## Lean

The project has one Lake library, `FlavorSingletCollinearPions`. Its facade imports eight declarations in `YMEYM.V118TrustedContracts` with their original names and source bytes. `t1_disk_source` and `qtds_finite_source` cover the scalar source and finite-vertex dictionary. `worldsheet_BG_polynomial`, `worldsheet_BG_regular` and `worldsheet_Peano` cover the worldsheet BG coefficients and regular expansion. `klt_half_endpoint`, `klt_full_endpoint` and `klt_alpha_dictionary` cover the KLT endpoint and parameter dictionary.

The two historical dimensional-reduction roots are `YMEYM.PureDRTransport20261018.actual_two_anchors_eq_cayley` and `YMEYM.PureDRTransport20261018.actual_V10_two_anchors_eq_cayley`. They relate the two-anchor Yang–Mills amplitudes to the Cayley amplitude at even multiplicity, on the regular cyclic domain stated by each theorem.

The pin is Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4` and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. Install the pinned Lean toolchain with Elan and run the source integrity check or the full local build from the repository root.

```text
python lean/build.py --verify-only
python lean/build.py
```

The scalar and DR manifests record source SHA-256 checksums and original paths. The original Windows line endings are kept when present. Seven DR dependencies contain only the declarations needed by the retained source closure, with the original byte ranges and checksums in the DR manifest. [Scalar sources](lean/source-manifest.json), [DR sources](lean/dr-source-manifest.json).

The local extraction check reused 646 authenticated project objects, elaborated the 28 affected modules and checked all ten interfaces with `--trust=0`. Both DR statement types match the historical Lean expression trees. The comparison also checks their transitive statement definitions, accounting for the relocation of the shared frame from its original module. A cold build, the official Comparator and the six external checker runs for this package are pending. [Local receipt](lean/extraction-receipt.json).

## Computer algebra

The [CAS guide](cas/README.md) gives replay commands, equation coverage, versions and the scope of the saved exact comparisons.
