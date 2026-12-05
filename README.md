# Flavor-Singlet Amplitudes from Collinear Pions

Sirui Wang and Bin Zhu.

This companion contains a Lean library and exact calculations in SymPy and Wolfram for the arXiv source `main.tex` (SHA-256 `dc54890095ebfacf618d6dd2786432b8df3909dc056cc5efbcf78c76a14cfdb2`), obtained by removing comments from the bound manuscript. The paper–Lean–CAS table locates the manuscript's claims, definitions, and inputs by row ID and equation label. The input guide explains how to read a row and which conclusions depend on the input it records. [Paper–Lean–CAS table](docs/paper-lean-cas.csv) · [Input guide](docs/concordance-inputs.md)

| Role of the input | Rows | Example |
|---|---:|---|
| Object identification | 111 | The contour phase fixes the meaning of `DiskKernelRows.E` (D010). The Cachazo–He–Yuan representation identifies the projected tree in P181. |
| Alternative derivation | 76 | Tensor-state sewing yields the physical cut in D062. The scalar proof uses its own cut identity. |
| Mathematical step | 2 | Momentum conservation and on-shell conditions simplify the denominators in P055 and D033. |

The table above groups 189 rows by their role in the argument. The CSV also classifies them by source, with 76 literature inputs, 26 physical inputs, and 87 conventions or definitions (73 labeled `Convention or definition` and 14 labeled `Convention`). All 26 physical inputs belong to alternative derivations. A further 44 rows record exact comparisons between the two computer algebra systems.

## Software release

The persistent identifier for software version 1.0.0 is [10.5281/zenodo.24852290](https://doi.org/10.5281/zenodo.24852290). The release includes the Lean library, the SymPy and Wolfram Language calculations, the verification records, and the paper–Lean–CAS concordance. The authors’ original software is licensed under the [Apache License 2.0](LICENSE). Third-party dependencies retain their own licenses. The manuscript is licensed separately. See [CITATION.cff](CITATION.cff) for the recommended software citation.

## Lean

The manuscript proofs form one Lake library, `FlavorSingletCollinearPions`. Its main import exposes eight declarations in `YMEYM.V118TrustedContracts` with their original names and source bytes. `t1_disk_source` and `qtds_finite_source` cover the scalar source equality and the finite-vertex dictionary. `worldsheet_BG_polynomial`, `worldsheet_BG_regular`, and `worldsheet_Peano` cover the worldsheet Berends–Giele (BG) coefficients and regular expansion. `klt_half_endpoint`, `klt_full_endpoint`, and `klt_alpha_dictionary` cover the Kawai–Lewellen–Tye (KLT) endpoint and the conversion between parameters.

Two dimensional-reduction theorems, `YMEYM.PureDRTransport20261018.actual_two_anchors_eq_cayley` and `YMEYM.PureDRTransport20261018.actual_V10_two_anchors_eq_cayley`, relate the two-anchor Yang–Mills amplitudes to the Cayley amplitude at even multiplicity, on the regular cyclic domain stated by each theorem.

The main import also exposes three theorems in the `PionProjection` namespace. `regularContract` fixes the sign of the two-trace-leg projection on the domain defined by `PionProjection.commonRegular`. `genericChannelsContract` proves that each proper channel invariant is nonzero in the generic massless, momentum-conserving function field. At equal splitting, `endpointContract` exhibits a rational representative with nonvanishing denominator and evaluates it on the Cayley column whenever its required odd-block propagators are regular. The theorem types, dependencies, and results of the incremental build are recorded in the statement source and projection manifest. [Statement source](lean/YMEYM/PionProjection.lean) · [Projection manifest](lean/pion-projection-manifest.json)

The projection audit checks exact theorem types, universe arities, and transitive axioms. After a local build, run `lake env lean --trust=0 audits/PionProjectionAudit.lean` from `lean/` to replay it. [Projection audit](lean/audits/PionProjectionAudit.lean)

The scalar source manifest for the imported results identifies 68 additional named results and the origin of each of the 197 modules added to the library. The main import exposes the selected results, including channel kinematics, regular-value algebra, and the adjacent-pole specialization. [Manifest of imported results](lean/migration-manifest.json)

### Reusing the Lean proofs

For a different scattering problem, import just the result you need. Its eight entries cover cancellation of simple poles, uniqueness from weighted soft zeros, vanishing on prime cuts, recursion on ordered blocks, truncated phase composition, realization of formal Gram matrices, first-order expansions of reciprocal propagator denominators, and identification of arcs on a directed cycle. Each entry links the original theorem to a worked example and a counterexample. [Lean toolkit and usage](toolkit/README.md)

### Adjacent double-soft expansion

The main import exposes eleven theorems in `PionProjection.DoubleSoft`. They give the leading and first-order terms of the Cayley tree amplitude for adjacent soft legs with momenta \(Xp\) and \(Xq\) on a conserving on-shell hard path. The remainder lies in \(X^2K[[X]]\). The physical domain is given by positional channel conditions and the hard neighbors' endpoint pairings with \(p+q\). The collinear specialization makes both soft operators vanish, including at equal splitting. The package also includes the analytic recoil bridge and the conversion of the coupling and soft-operator conventions to those of Du and Luo (arXiv:1505.04411), reference [28] of the manuscript. [Double-soft guide](lean/double-soft-guide.md) · [Theorem types and source manifest](lean/double-soft-manifest.json)

The double-soft guide belongs to the Lean tree recorded in the verification receipt and is left unchanged. In its table, "Ref. 13" is a mistaken label: it is the manuscript's citation key `Ref13`, not a printed reference number, and denotes Du and Luo (arXiv:1505.04411), reference [28] of the manuscript. "Advisor's implication" is the theorem `advisorChain`, which gives the \(X^2\) factor of the split amplitude in Eq. (3.58) of the manuscript.

### Build and verification

The project uses Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4` and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. Install the pinned Lean toolchain with Elan and run the source integrity check or the full local build from the repository root.

```text
python lean/build.py --verify-only
python lean/build.py
```

The kernel replay guide explains how to export the compiled library and check that the export contains the mathematical declarations. [Kernel replay guide](verification/README.md)

The scalar and dimensional-reduction (DR) manifests record source SHA-256 checksums and original paths. The library preserves the original Windows line endings where present. Seven DR dependencies retain only the declarations used by the imported proofs. The DR manifest records their original byte ranges and checksums. [Scalar sources](lean/source-manifest.json) · [DR sources](lean/dr-source-manifest.json)

Comments at the top of some Lean modules are development notes written when the module was added. Some describe a statement as open or awaiting review although a later module proves it. The comments are left unchanged so that the sources match the verified build. The status of each manuscript statement is given by the theorem manifests, the concordance, and the final verification: every module was built with `--trust=0`, the official Comparator matched all 93 theorem statements to the frozen statements, the theorem types and transitive axioms were audited, and the concordance records how each Lean definition corresponds to the manuscript's objects.

To verify the extracted library, the build reused 646 authenticated project objects. Lean elaborated the 28 DR modules that required a rebuild, `YMEYM.V118TrustedContracts`, and the main import, then checked all ten theorem interfaces. The Lake package passes `--trust=0` to Lean. Both DR statement types match the expression trees in the original library. The comparison also checks the transitive definitions in their statements and accounts for the relocation of the shared frame. [Extraction receipt](lean/extraction-receipt.json)

The scalar baseline at `68f19f17` completed a cold build of 882 modules. Its export contains 107,324 declarations, including all 29,912 safe, total project declarations. It omits the 132 partial implementation companions that the compiler generates for recursive definitions; the exporter follows every dependency of the theorem roots, and all six kernels accepted the export without them, so no exported declaration refers to them. The official Comparator matched all 11 theorem statements and exited with status 0. [Baseline receipt](verification/baseline-68f19f17.json) · [Export selection](verification/README.md)

For the adjacent double-soft expansion, native Lean `--trust=0` elaborated the 26 new modules and the main import using authenticated objects from that baseline. An audit through the main import compared the types of all eleven theorems with the archived statements. It also checked each theorem's defining module, universe arity, and transitive axioms. [Double-soft manifest](lean/double-soft-manifest.json)

## Computer algebra

The CAS guide gives replay commands, equation coverage, software versions, and the scope of the saved exact comparisons. [CAS guide](cas/README.md)

The double-soft SymPy and Wolfram Language scripts check six physical examples, including a recoil with a vanishing individual pairing, and nine negative controls on the general witness. The exact outputs and their hashes accompany the scripts. [Double-soft CAS checks](cas/general_soft/frozen_witnesses/README.md) · [Dual CAS receipt](cas/general_soft/frozen_witnesses/receipt.json)

## Additional theorem statements for the complete scalar manuscript

The theorem manifest records 38 additional theorems and their source modules. They cover projected and Cayley residues, planar channels, soft shifts, the reduced Pfaffian, the contact-term argument, and the normalization in equation (3.52). The manifest retains its original filename, `round8-manifest.json`. The comparison targets include the eight scalar interfaces, the three `PionProjection` interfaces (group `dr` in that file), and all later frozen statements. The correspondence table lists the all-multiplicity hidden-zero conjecture for wider rectangles as an open question under H18, its identifier in the archived statement. [Theorem manifest](lean/round8-manifest.json) · [Comparison targets](verification/frozen-targets-93.json)

## Final verification

The cold build checked all 1,134 project modules in 4 h 46 min 48 s with the pinned toolchain and Mathlib cache. The official Comparator reported a match for all 93 theorem statements. Lean default, Lean paranoid, Lean4Lean, con-leche, and con-ron accepted the complete export with SHA-256 `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`. The first official run started all six checkers. The operating system killed Nanoda for lack of memory (exit code 137), and the run ended with exit code 1. The second official run also exhausted memory in Nanoda and ended with exit code 137.

In a supplemental check, the same Nanoda binary read the same export with one worker. It exited with code 137 after 23 min 25 s, with a sampled peak proportional set size of 46.21 GiB. The automated receipt recorded an indeterminate exit. The host's crash directory recorded a dump from `snapd` during the run and had no Nanoda dump. The Linux kernel identified the Nanoda process (PID 7308) as an out-of-memory victim. The final record preserves the automated status and lists five acceptances from the first official run. [Verification receipt and kernel log excerpt](verification/final-93.json)
