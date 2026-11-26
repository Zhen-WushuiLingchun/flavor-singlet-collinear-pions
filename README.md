# Flavor-singlet collinear pions

This repository accompanies the flavor-singlet collinear pion manuscript. It contains the scalar Lean library and exact SymPy and Wolfram Language calculations. The CAS snapshot uses equation labels from the manuscript revision preceding the hidden-zero section.

## Lean

The project has one Lake library, `FlavorSingletCollinearPions`. Its facade imports eight declarations in `YMEYM.V118TrustedContracts` with their original names and source bytes. `t1_disk_source` and `qtds_finite_source` cover the scalar source and finite-vertex dictionary. `worldsheet_BG_polynomial`, `worldsheet_BG_regular` and `worldsheet_Peano` cover the worldsheet BG coefficients and regular expansion. `klt_half_endpoint`, `klt_full_endpoint` and `klt_alpha_dictionary` cover the KLT endpoint and parameter dictionary.

The two historical dimensional-reduction roots are `YMEYM.PureDRTransport20261018.actual_two_anchors_eq_cayley` and `YMEYM.PureDRTransport20261018.actual_V10_two_anchors_eq_cayley`. They relate the two-anchor Yang–Mills amplitudes to the Cayley amplitude at even multiplicity, on the regular cyclic domain stated by each theorem.

The main import also exposes three theorems in the `PionProjection` namespace. `regularContract` fixes the sign of the two-trace-leg projection on the common regular domain. `genericChannelsContract` proves that each proper channel invariant is nonzero in the generic massless, momentum-conserving function field. At equal splitting, `endpointContract` exhibits a rational representative with nonvanishing denominator and evaluates it on the Cayley column whenever its required odd-block propagators are regular. The three theorem types, their dependencies and the native warm-build results are recorded in the [frozen statements](lean/YMEYM/PionProjection.lean) and [projection manifest](lean/pion-projection-manifest.json).

The [root audit](lean/audits/PionProjectionAudit.lean) checks exact theorem types, universe arities and transitive axioms. After a local build, run `lake env lean --trust=0 audits/PionProjectionAudit.lean` from `lean/` to replay it.

The [scalar migration manifest](lean/migration-manifest.json) identifies 68 additional named results and the source of each retained module. The migration adds 197 modules. The main import exposes the selected results, including channel kinematics, regular-value algebra and the adjacent-pole specialization.

### Adjacent double-soft expansion

The main import exposes eleven frozen theorems in `PionProjection.DoubleSoft`. They give the leading and first-order terms of the Cayley tree amplitude for adjacent soft legs with momenta \(Xp\) and \(Xq\) on a conserving on-shell hard path. The expansion has a remainder in \(X^2K[[X]]\), with its physical domain stated in terms of positional channel conditions and the hard neighbors' endpoint pairings with \(p+q\). The collinear specialization makes both soft operators vanish, including at equal splitting. The package also includes the analytic recoil bridge and the coupling and soft-operator conversion to Ref. 13. [Double-soft guide](lean/double-soft-guide.md), [frozen types and source manifest](lean/double-soft-manifest.json).

### Build and verification

The pin is Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4` and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. Install the pinned Lean toolchain with Elan and run the source integrity check or the full local build from the repository root.

```text
python lean/build.py --verify-only
python lean/build.py
```

The [kernel replay guide](verification/README.md) describes how to export a compiled library and test that its mathematical declarations are retained.

The scalar and DR manifests record source SHA-256 checksums and original paths. The original Windows line endings are kept when present. Seven DR dependencies contain only the declarations needed by the retained source closure, with the original byte ranges and checksums in the DR manifest. [Scalar sources](lean/source-manifest.json), [DR sources](lean/dr-source-manifest.json).

The historical extraction check reused 646 authenticated project objects, elaborated the 28 affected modules and checked all ten interfaces with `--trust=0`. Both DR statement types match the historical Lean expression trees. The comparison also checks their transitive statement definitions, accounting for the relocation of the shared frame from its original module. [Extraction receipt](lean/extraction-receipt.json).

The scalar baseline at `68f19f17` completed a cold build of 882 modules. Its initial export included 132 compiler-generated partial definitions as roots, which three checkers rejected. The corrected export retains all 107,324 other declarations with identical types and bodies. The official Comparator compared all 11 frozen interfaces and exited with status 0 after all six kernels accepted the same file. [Baseline receipt](verification/baseline-68f19f17.json).

For the double-soft successor, native Lean `--trust=0` elaborated the 26 new modules and the main import using authenticated baseline objects. An audit through that import checked all eleven frozen theorem types, their owners, universe arities and transitive axioms. A cold build, official Comparator and six-checker replay on a full export of the successor remain pending. [Double-soft manifest](lean/double-soft-manifest.json).

## Computer algebra

The [CAS guide](cas/README.md) gives replay commands, equation coverage, versions and the scope of the saved exact comparisons.

The double-soft SymPy and Wolfram Language scripts check six physical examples, including a recoil with a vanishing individual pairing, and the nine negative controls on the general witness. The exact outputs and their hashes are included. [Double-soft CAS checks](cas/general_soft/frozen_witnesses/README.md), [dual CAS receipt](cas/general_soft/frozen_witnesses/receipt.json).
