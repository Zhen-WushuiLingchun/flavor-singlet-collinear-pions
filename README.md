# Flavor-singlet collinear pions

This repository accompanies the flavor-singlet collinear pion manuscript. It contains the scalar Lean library and exact SymPy and Wolfram Language calculations. The CAS snapshot uses equation labels from the manuscript revision preceding the hidden-zero section.

## Lean

The project has one Lake library, `FlavorSingletCollinearPions`. Its facade imports eight declarations in `YMEYM.V118TrustedContracts` with their original names and source bytes. `t1_disk_source` and `qtds_finite_source` cover the scalar source and finite-vertex dictionary. `worldsheet_BG_polynomial`, `worldsheet_BG_regular` and `worldsheet_Peano` cover the worldsheet BG coefficients and regular expansion. `klt_half_endpoint`, `klt_full_endpoint` and `klt_alpha_dictionary` cover the KLT endpoint and parameter dictionary.

The two historical dimensional-reduction roots are `YMEYM.PureDRTransport20261018.actual_two_anchors_eq_cayley` and `YMEYM.PureDRTransport20261018.actual_V10_two_anchors_eq_cayley`. They relate the two-anchor Yang–Mills amplitudes to the Cayley amplitude at even multiplicity, on the regular cyclic domain stated by each theorem.

The main import also exposes three theorems in the `PionProjection` namespace. `regularContract` fixes the sign of the two-trace-leg projection on the common regular domain. `genericChannelsContract` proves that each proper channel invariant is nonzero in the generic massless, momentum-conserving function field. At equal splitting, `endpointContract` exhibits a rational representative with nonvanishing denominator and evaluates it on the Cayley column whenever its required odd-block propagators are regular. The three theorem types, their dependencies and the native warm-build results are recorded in the [frozen statements](lean/YMEYM/PionProjection.lean) and [projection manifest](lean/pion-projection-manifest.json).

The [root audit](lean/audits/PionProjectionAudit.lean) checks exact theorem types, universe arities and transitive axioms. After a local build, run `lake env lean --trust=0 audits/PionProjectionAudit.lean` from `lean/` to replay it.

The pin is Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4` and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. Install the pinned Lean toolchain with Elan and run the source integrity check or the full local build from the repository root.

```text
python lean/build.py --verify-only
python lean/build.py
```

The scalar and DR manifests record source SHA-256 checksums and original paths. The original Windows line endings are kept when present. Seven DR dependencies contain only the declarations needed by the retained source closure, with the original byte ranges and checksums in the DR manifest. [Scalar sources](lean/source-manifest.json), [DR sources](lean/dr-source-manifest.json).

The local extraction check reused 646 authenticated project objects, elaborated the 28 affected modules and checked all ten interfaces with `--trust=0`. Both DR statement types match the historical Lean expression trees. The comparison also checks their transitive statement definitions, accounting for the relocation of the shared frame from its original module. A cold build, the official Comparator and the six external checker runs for this package are pending. [Local receipt](lean/extraction-receipt.json).

The [scalar migration manifest](lean/migration-manifest.json) identifies 68 additional named results and the source of each retained module. The migration adds 197 modules. The single library import exposes the selected results, including channel kinematics, regular-value algebra and the adjacent-pole specialization.

## Computer algebra

The [CAS guide](cas/README.md) gives replay commands, equation coverage, versions and the scope of the saved exact comparisons.
