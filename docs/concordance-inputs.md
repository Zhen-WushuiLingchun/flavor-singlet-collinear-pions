# Manuscript, Lean proofs, and CAS evidence

The concordance uses stable row IDs to locate the manuscript's claims, equations, and conventions. Its TeX line numbers refer to the arXiv source `main.tex` (SHA-256 `dc54890095ebfacf618d6dd2786432b8df3909dc056cc5efbcf78c76a14cfdb2`), obtained by removing comments from the bound manuscript. Lean records proofs using explicit definitions and theorem statements. The computer algebra systems (CAS) check coefficients and exact values. The **Evidence category** column identifies the evidence for a row, and **Role** explains how the manuscript uses the input. A row can record both a mathematical proof and the identification of its formal object. Read a claim with hypotheses alongside its **Scope** and linked Lean statement. [Concordance](paper-lean-cas.csv)

## Terms used in the concordance

- **Hard legs, parent momentum, and equal splitting.** The hard legs are the external legs other than the two equally split boundary legs. After projection they are pions with momenta $k_i$. The parent momentum $P$ is the momentum of the flavor-singlet source. Before projection it is the momentum of the graviton in the disk interior, with $P^2=0$. Equal splitting divides $P$ between two boundary legs, called half-parent legs, each carrying $P/2$.
- **Charge.** The source charge of hard leg $i$ is $t_i=2P\cdot k_i$.
- **Words and orderings.** A word is an ordered list of external-leg labels. A hard word contains only hard legs. The admissible orderings are the permutations of the hard legs listed by `YMEYM.DiskKernelRows.columns`. Appending the two half-parent legs to an ordering gives an equal-split word. An odd block consists of an odd number of consecutive legs in the word. The pion current for a single leg is 1.
- **Channels.** A channel invariant is the square of the total momentum of a set of external legs. The channels of an ordered tree use consecutive legs in the word. A hard channel contains only hard legs. A mixed or half-parent channel contains hard legs and one half-parent leg. A marked channel is the one singled out by a theorem to vanish at the point under consideration, with the other channels required to be nonzero.
- **Regularity.** Regular kinematics have all required channel invariants nonzero. `YMEYM.DiskSource.RegularWord` requires the squared total momentum of each odd block of length at least three to be nonzero whenever at least two entries of the word lie outside the block. For example, the condition skips a block of length 3 in a word of length 4. `YMEYM.DiskSource.RegularChannels` checks `RegularWord` on each admissible equal-split word after removing its last entry, and on every cyclic rotation of the hard word. The common regular domain consists of the kinematic points satisfying all these conditions.
- **Kernel rows, weight-two periods, and the disk source.** The phase weights are expanded in the string parameter $\xi$, with linear and cubic coefficient rows $K_1$ and $K_3$. The second-order coefficient matrix $P_2$ in the $\alpha'$ expansion of the disk periods is called the weight-two period. The scalar disk source is $2(K_3C+K_1P_2C/6)$, where $C$ is the equal-split column of Cayley trees. In Lean the source is `YMEYM.DiskSource.diskSource`.
- **Power-series paths.** Theorems for poles express the momenta as formal power series in a parameter $X$. A quantity is regular along the path when it has a power series in $X$. A simple zero is a channel of the form $X$ times a power series with nonzero constant term.
- **Manuscript derivation.** This is the argument given in the manuscript itself.

### Citation keys

The companion uses citation keys from the manuscript's TeX source, such as `Ref08`, as well as printed reference numbers and arXiv identifiers. The table maps these identifiers to the entries in the manuscript's bibliography.

| Key | Printed number | Reference | arXiv |
| --- | --- | --- | --- |
| `Ref30` | [1] | S. Stieberger, "Open & Closed vs. Pure Open String Disk Amplitudes" | 0907.2211v2 |
| `Ref08` | [2] | S. Stieberger and T. R. Taylor, "Disk Scattering of Open and Closed Strings (I)", Nucl. Phys. B 903 (2016) 104–117 | 1510.01774v1 |
| `Ref06` | [3] | S. Stieberger and T. R. Taylor, "Graviton as a Pair of Collinear Gauge Bosons", Phys. Lett. B 739 (2014) 457–461 | 1409.4771v2 |
| `Ref41` | [6] | D. Nandan, J. Plefka, O. Schlotterer, and C. Wen, "Einstein–Yang–Mills from pure Yang–Mills amplitudes", JHEP 10 (2016) 070 | 1607.05701v2 |
| `Ref07` | [8] | J. Dong and S. Stieberger, "Subleading Collinear Limits of Yang–Mills Amplitudes from Recursions" | 2609.00120v1 |
| `Ref11` | [9] | J. Dong and S. Stieberger, "Subleading Collinear Limits of Yang–Mills Amplitudes from Gravity" | 2609.00153v1 |
| `Ref10` | [13] | J. Dong, X. Li, and F. Zhu, "Pions from higher-dimensional gluons: general realizations and stringy models", JHEP 07 (2024) 149 | 2404.11648v2 |
| `Ref03` | [15] | D. A. Ivanov and M. A. Skvortsov, "Dyson–Maleev representation of nonlinear sigma-models", J. Phys. A 41 (2008) 215003 | 0801.2180v1 |
| `Ref04` | [16] | Q. Cao, Z. Han, and F. Zhu, "NLSM amplitudes from a quartic two-derivative theory" | 2607.27345v1 |
| `Ref18` | [17] | C. R. Mafra and O. Schlotterer, "Non-abelian Z-theory: Berends–Giele recursion for the α′-expansion of disk integrals", JHEP 01 (2017) 031 | 1609.07078v2 |
| `Ref16` | [18] | J. Broedel, O. Schlotterer, S. Stieberger, and T. Terasoma, "All order α′-expansion of superstring trees from the Drinfeld associator", Phys. Rev. D 89 (2014) 066014 | 1304.7304v2 |
| `Ref51` | [19] | F. A. Berends and W. T. Giele, "Recursive Calculations for Processes with n Gluons", Nucl. Phys. B 306 (1988) 759–808 | none |
| `Ref37` | [20] | Z. Guo and X. Yan, "One-loop unifying relations between Yang–Mills theory and the nonlinear sigma model from Berends–Giele currents" | 2610.25972v2 |
| `Ref50` | [23] | N. E. J. Bjerrum-Bohr, P. H. Damgaard, and P. Vanhove, "Minimal Basis for Gauge Theory Amplitudes", Phys. Rev. Lett. 103 (2009) 161602 | 0907.1425v2 |
| `Ref27` | [26] | S. Rajan, S. Sverrisdóttir, and B. Sturmfels, "Kinematic Varieties for Massless Particles", Le Matematiche 80 (2025) 453–471 | 2408.16711v2 |
| `Ref12` | [27] | F. Cachazo, S. He, and E. Y. Yuan, "New Double Soft Emission Theorems", Phys. Rev. D 92 (2015) 065030 | 1503.04816v1 |
| `Ref13` | [28] | Y.-J. Du and H. Luo, "On single and double soft behaviors in NLSM", JHEP 08 (2015) 058 | 1505.04411v4 |
| `Ref15` | [30] | C. Cheung, K. Kampf, J. Novotny, C.-H. Shen, and J. Trnka, "On-Shell Recursion Relations for Effective Field Theories", Phys. Rev. Lett. 116 (2016) 041601 | 1509.03309v1 |
| `HzAHCD` | [31] | N. Arkani-Hamed, Q. Cao, J. Dong, C. Figueiredo, and S. He, "Hidden zeros for particle/string amplitudes and the unity of colored scalars, pions and gluons", JHEP 10 (2024) 231 | 2312.16282 |
| `HzDiagrammatic` | [32] | Y. Li, T. Wang, T. Brauner, and D. Roest, "Diagrammatic Derivation of Hidden Zeros and Exact Factorization of Pion Scattering Amplitudes", Phys. Rev. Lett. 135 (2025) 181601 | 2412.14858 |
| `HzBulk` | [33] | Q. Cao and L. Zhang, "General Form Factors from String Amplitudes" | 2611.02730 |
| `HzExactSplittings` | [34] | Y. Li and L. Rodina, "From Hidden Zeros to Exact Splittings and New Zeros" | 2610.01775 |
| `HzClassicalSplittings` | [35] | Y. Li, L. Rodina, and Z.-Z. Wang, "Exact Splitting of Amplitudes and One-Loop Integrands: A Classical Origin of Zeros" | 2611.06810 |
| `HzSmooth` | [37] | C. R. T. Jones and S. Paranjape, "Smooth Splitting and Zeros from On-Shell Recursion", JHEP 07 (2025) 251 | 2505.02520 |
| `Ref33` | [47] | A. A. Tseytlin, "Heterotic–type I superstring duality and low-energy effective actions", Nucl. Phys. B 467 (1996) 383–395 | hep-th/9512081v1 |
| `Ref53` | [50] | F. Cachazo, S. He, and E. Y. Yuan, "Scattering of Massless Particles in Arbitrary Dimensions", Phys. Rev. Lett. 113 (2014) 171601 | 1307.2199v2 |
| `Ref54` | [51] | F. Cachazo, S. He, and E. Y. Yuan, "Scattering of Massless Particles: Scalars, Gluons and Gravitons", JHEP 07 (2014) 033 | 1309.0885v1 |
| `DolanGoddard2014` | [52] | L. Dolan and P. Goddard, "Proof of the Formula of Cachazo, He and Yuan for Yang-Mills Tree Amplitudes in Arbitrary Dimension", JHEP 05 (2014) 010 | 1311.5200 |

### Labels for Lean statements

Some cells name Lean statements by a short label.

- **S1–S8** are the eight theorems of `YMEYM.V118TrustedContracts`, in the order of that file: `t1_disk_source`, `qtds_finite_source`, `worldsheet_BG_polynomial`, `worldsheet_BG_regular`, `worldsheet_Peano`, `klt_half_endpoint`, `klt_full_endpoint`, and `klt_alpha_dictionary`.
- **A1–A3, G1, and G2** are the steps of the adjacent double-soft expansion, proved by the theorems `a1`, `a2`, `a3`, `g1`, and `g2` of `PionProjection.DoubleSoft`. [Double-soft guide](../lean/double-soft-guide.md)
- **H01–H31** are the labels of the archived statements for Section 5 of the manuscript, listed in the table below. All of them are in the namespace `PionProjection.HiddenZeros`. H02a and H02b are the two statements under H02. [Archived statements](contracts/batch2-statements.lean.txt)
- **X01–X06** mark the six comparisons with the literature in Section 5. They have no Lean statement.

| Label | Statements in `PionProjection.HiddenZeros` | Subject |
| --- | --- | --- |
| H01 | `SourceRepresentationContract` | The two representations of the source tree |
| H02 | `GenericDiskContract` (H02a), `DiskValueContract` (H02b) | The disk coefficient as a regular value |
| H03 | `TransportContract`, `RegularValueUniqueContract` | Transport to the table of invariants and uniqueness of regular values |
| H04–H06, H11, H12 | `SkinnyZeroContract`, `BulkZeroContract`, `RectangleDegenerationContract` | The zero loci, the skinny zero, and the bulk zero |
| H07–H10 | `RootedContract`, `SkinnyReleaseContract` | Sourced currents and the rooted expansion |
| H13–H15 | `TwoRootContract`, `TwoRootSupportContract`, `TwoPionArcContract` | The two-pion arc |
| H16, H17 | `WideEightContract` (H16), `FixtureContract` (H17) | Wider rectangles at eight points, and exact values at fixed rational samples |
| H18 | `WideRectangleConjecture` | The open conjecture for wider rectangles |
| H19–H23 | `SevenCompactContract`, `SevenReducedContract`, `SevenSumContract`, `SevenHardReleaseContract`, `SevenChargeReleaseContract` | The seven-point relations |
| H24–H30 | `LocalDifferenceContract`, `ChargeMapContract`, `BulkQuarticContract`, `SkinnyReachContract`, `RegularPointContract`, `ContactProductContract`, `ContactUniquenessContract` | Contact terms |
| H31 | `DiskPointsContract` | Five seven-point values of the disk coefficient |

## Lean proofs and verification

Lean proves claims formulated using the library's definitions and explicit mathematical hypotheses. A frozen statement is a theorem type fixed before checking, with its objects, quantifiers, and hypotheses. The 38 additional statements cover residues of ordered trees, momentum-conserving shifts that soften each leg in turn, the reduced Pfaffian, the contact polynomial left after pole cancellation, and the bilinear contraction identity in Eq. (3.52). An ordered tree assembles vertices in the prescribed external-leg order. A residue is the coefficient of a simple pole in a channel. A Pfaffian is a signed sum over pairings for a skew-symmetric matrix. A reduced Pfaffian uses a submatrix obtained by deleting two rows and columns, with the prescribed normalization. The theorem manifest retains its original filename, `round8-manifest.json`. [Frozen statements](../verification/frozen-targets-93.json) · [Theorem manifest and sources](../lean/round8-manifest.json)

| Check | What it establishes |
|---|---|
| Cold build | All 1134 project modules were built from the pinned source using the pinned Lean toolchain and the existing Mathlib cache. The build produced the project objects afresh. |
| Official Comparator | The Comparator checked the theorem types and the definitions they depend on against independently frozen statements. All 93 matched. |
| Kernel replay | The checkers all used the complete export `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`. Five accepted the proof terms. Nanoda ran out of memory before reaching a verdict. |

The verification used the fixed axiom list `propext`, `Classical.choice`, and `Quot.sound`.

The first official run started all six checkers. Lean default, Lean paranoid, Lean4Lean, con-leche, and con-ron accepted the complete export. The operating system killed Nanoda for lack of memory (exit code 137), and the run ended with exit code 1. The second official run also exhausted memory in Nanoda and ended with exit code 137. In the supplemental check, the same Nanoda binary read the same export with one worker. It exited with code 137 after 23 min 25 s, with a sampled memory peak of 46.21 GiB. The receipt retains the automated status of indeterminate. The Windows crash directory recorded a dump from `snapd` during the run and had no Nanoda dump. The Linux kernel log identifies Nanoda (PID 7308) as an out-of-memory victim. The final results are five acceptances and no verdict from Nanoda. [Verification receipt and kernel log excerpt](../verification/final-93.json)

These checks establish the formal statements and proofs in the library within the verification scope above. The identifications below explain how the formal objects represent the physical amplitudes in the manuscript. [Export and replay guide](../verification/README.md)

## Roles of inputs in the proof

The four evidence categories **Literature input**, **Physical input**, **Convention or definition**, and **Convention** together contain 189 rows. The two categories for conventions account for 87 rows. Entries with object identifications and a mathematical proof remain listed separately under **Proved in Lean**.

| Role | Number of rows | Purpose and effect on the proof |
|---|---:|---|
| Object identification | 111 | A result from the literature, a polarization choice, or a normalization convention identifies a Lean definition with an object from physics or the literature. The formal theorem uses that definition directly, with its stated hypotheses. Revising the identification calls for reassessing the physical interpretation. The theorem continues to hold for its original definitions and hypotheses. |
| Alternative derivation | 76 | These inputs supply an independent derivation or physical interpretation in the manuscript, such as sewing the unprojected tensor amplitudes over physical states. The corresponding Lean result follows from its own explicit mathematical definitions and hypotheses. Each row lists the theorem that establishes the corresponding conclusion. |
| Mathematical step | 2 | The mathematical conditions enter the stated equality. The corresponding theorem gives the conditions as hypotheses or includes them in its definitions, thereby specifying the domain of the conclusion. |

### Hypotheses used in the calculation

In P055 and D033, momentum conservation and the null parent condition $P^2=0$ give $t_j+t_k=s_{1i}-s_{jk}$, where the source charge is $t_i=2P\cdot k_i$ and the Mandelstam invariant is $s_{ij}=2k_i\cdot k_j$. The manuscript uses the relation to simplify common denominators and charges for the two columns. The Lean theorem `YMEYM.DiskKernelRows.six_point_source_canonical` explicitly assumes that the five legs are massless, conserve momentum, and have seven nonzero channels. Its proof reduces to `YMEYM.DiskKernelRows.source_five_core`. This theorem expresses the kinematic conditions as identities on the table entries in five independent invariants $(a,b,c,d,e)=(s_{12},s_{13},s_{14},s_{23},s_{24})$, and requires $b+c+d+e$, $b+e$, and $c+d$ to be nonzero. The proof computes the cubic source coefficient for the six-point ordering on that endpoint table, which the manuscript uses for its five-point seed. The denominator conditions and table identities specify the theorem's domain. [Theorem and coordinate hypotheses](../lean/YMEYM/DiskKernelRows.lean)

### How the manuscript uses physical inputs

All 26 rows labeled **Physical input** are instances of **Alternative derivation**. The tensor derivation uses disk amplitudes with polarization indices. Cut sewing expresses a residue as a product of the lower-point amplitudes on either side, summed over the propagating internal states. The corresponding Lean proofs work with the algebraic disk source, period coefficients, and ordered chiral trees under the regularity and kinematic hypotheses of each theorem.

| Stable row ID | Physical inputs in the manuscript and the corresponding Lean results |
|---|---|
| `P006.2`, `P033.2`, `P073.1`, `P073.2`, `P073.3`, `P074`, `D045`, `P075`, `D046`, `P076.1`, `P076.2`, `P078`, `D048`, `P080`, `P097`, `D062`, `P098` | The manuscript sews unprojected disk amplitudes and uses reflection along the trace direction and the physical state sum to explain the intermediate pion factor. `YMEYM.LowerCyclicIH265.cyclicCutResidueIdentity_of_IH` proves the residue equality from scalar cut data, momentum conservation, masslessness, regularity of the relevant channels, and induction on strictly lower multiplicity. |
| `P081.1`, `P081.2`, `P092.2`, `P093`, `D059`, `P095`, `D061` | The manuscript factorizes the lower-point tensors in the half-parent channel and cancels the residues using opposite phases. With a simple zero in the marked half-parent channel and the other channels nonzero, `YMEYM.PositionalDenominatorDictionary220.actual_source_half_parent_regular_of_generic` proves that the algebraic disk source is regular there. |
| `P096.1` | The manuscript explains that two crossing planar channels with neither block contained in the other cannot occur in the same tree, so a half-parent pole is at most simple. `PionProjection.PlanarTrees.sameChannelContract` proves that four marking choices give the same channel value at equal splitting. `PionProjection.PlanarTrees.crossingContract` proves that both blocks cannot occur as cuts of one planar tree. The scalar proof uses the theorem in the preceding row to establish regularity of the disk source in the half-parent channel. |
| `P099.3` | The manuscript uses the four-point tensor amplitude to identify the exceptional cut with one hard leg on one side. `YMEYM.LowerCyclicIH265.source_sub_tree_regular_soft_boundary` proves that the difference between the scalar source and the local tree has a power-series representative along the specified conserving, massless, regular soft path. |

## Object identification index

The index covers all 111 rows classified as an input whose role is **Object identification**. Each entry gives the identified library definitions, the stable row IDs, and the manuscript step that uses the input. An entry can list several definitions when one physical formula fixes them together. Here disk periods are coefficient matrices in the low-energy expansion of ordered open-string disk integrals that multiply columns of tree amplitudes. The Berends–Giele (BG) recursion builds longer currents from shorter ordered words. Kawai–Lewellen–Tye (KLT) relations organize the periods and kinematic kernels in string amplitudes.

### Disk amplitudes, periods, and ordering weights

| Lean object | Stable row ID | How the manuscript uses the identification |
|---|---|---|
| `YMEYM.DiskSource.diskSource` | `P001.1`, `P002.1`, `P009.1`, `P010.1`, `P011`, `D003`, `P013`, `P014` | The disk relation expresses a graviton in the disk interior as two boundary insertions, each carrying half the momentum. This specifies the projected amplitude corresponding to the scalar source. |
| `YMEYM.DiskSource.diskSource` | `P021`, `P031.2`, `D017`, `P043.2`, `D024.2`, `P189`, `P190.2`, `D111`, `P191.2` | The relative contributions of the two contours, external-wave units, and overall normalization identify the physical mixed-disk coefficient with the scalar source. |
| `YMEYM.DiskKernelRows.K1row` | `P002.2`, `P018`, `D007` | The field-theory limit identifies the leading ordering weight with the linear kernel row. |
| `YMEYM.DiskKernelRows.K1row`, `YMEYM.DiskKernelRows.K3row` | `P003.5`, `P019.2`, `P039.2`, `D021.3` | Momenta and orderings determine the disk weights. Linearity of the finite matrix allows the polarization projection to be applied inside each ordered amplitude. |
| `YMEYM.DiskKernelRows.K1row`, `YMEYM.DiskKernelRows.K3row` | `P009.2`, `P012`, `D004`, `P025.2` | The sine weight and the convention for taking the even phase part determine the linear and cubic kernels. The tree column and polarizations stay fixed when forming the phase combination. |
| `YMEYM.DiskKernelRows.diskSourceCanonical` | `P058.2` | The six cubic weights in Eq. (5.13) of Dong and Stieberger (arXiv:2609.00120v1) give Eq. (3.14) after removing the common πζ₂/2 and multiplying by ζ₂/π² = 1/6. The seed calculation compares the six entries. The published weights multiply strict finite Yang–Mills coefficients. The pion column uses the complete reduced tree at equal splitting. The projected adjacent channel vanishes there by Eq. (3.4). |
| `YMEYM.DiskKernelRows.K1row`, `YMEYM.DiskKernelRows.K3row`, `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P032`, `D018`, `P044`, `D025`, `P191.1` | The identification specifies the two pieces of the scalar disk source, the linear kernel times the weight-two period and the cubic kernel times the leading amplitude. |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P027`, `D014`, `P028.1`, `P029`, `P117.3`, `P192` | The expansion of the disk periods in a fixed ordered basis gives the required low-order coefficients. The polynomial form of the weight-two term lets it take a soft limit in that basis. |
| `YMEYM.KLTPolynomialContinuation20261008.continuedPolynomial`, `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P206.1` | The identification passes from the coefficient of the ordered integral to the low-energy polynomial used in the comparison, keeping the evaluation convention for the weight-two period. |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod`, `PionProjection.projectedTree` | `P020.1`, `D008` | An ordered open-string tree is the product of a period matrix and a Yang–Mills tree vector. That relation specifies the two objects from which the projected weight-two term is extracted. |
| `YMEYM.DiskKernelRows.termsOf`, `YMEYM.DiskKernelRows.E` | `P022`, `D009` | The contour formula in Ref08 fixes the terms in the ordering sum and the phase to retain in each term. |
| `YMEYM.DiskKernelRows.E` | `P023`, `D010`, `P024.1` | The contour phase from the literature is the inversion sum in Eq. (2.8). The library computes its low-order kernel coefficients from this scalar exponent. |
| `YMEYM.DiskPeriodBG.numer`, `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P083`, `P197`, `P200.1`, `P204`, `D116`, `P205` | The boundary residue of the ordered disk integral corresponds to a convolution at lower multiplicity in the BG recursion. The calculation checks this in the original BG period coefficients, then constructs the weight-two period. The factorization is used before imposing fixed-dimensional Gram relations. |
| `YMEYM.DiskActualPeriodSpecialization.actualPeriod` | `P195`, `D113`, `P196` | The endpoint string-slope units and their weight-two coefficient determine the conversion between the two KLT endpoint normalizations. |
| `YMEYM.ActualPeriodTransport20261007.actualPeriod` | `P198`, `D114`, `P199.1` | The identification fixes the integration order of the actual ordered integral and the cyclic representative of its Parke–Taylor factor. This factor is the reciprocal of the product of adjacent puncture-coordinate differences and specifies the order of the word. |

`YMEYM.V118TrustedContracts.t1_disk_source` proves equality of the defined scalar disk source and the local chiral tree on the momentum-conserving, massless, common regular domain. `worldsheet_BG_polynomial` verifies the denominator-cleared polynomial, and `worldsheet_BG_regular` verifies the rational coefficients at regular points. `worldsheet_Peano` proves that the actual ordered integral has a second-order expansion as $\alpha'\to0^+$ on the stated convergence domain, with the remainder divided by $\alpha'^2$ tending to zero. The three KLT interfaces verify the conversions for the equal-split endpoint and the string slope. The contour relations explain how these quantities enter the physical mixed disk amplitude. [Scalar source, integral coefficients, and period statements](../lean/YMEYM/V118TrustedContracts.lean)

### Projected Yang–Mills trees and the local chiral source

The projection uses two orthogonal spaces for the physical momenta and their copies. The trace legs are two external legs with the same polarization along a common trace direction. The other legs use the prescribed momentum-copy polarizations.

| Lean object | Stable row ID | How the manuscript uses the identification |
|---|---|---|
| `YMEYM.DiskSource.Cvec` | `P004.2`, `P034.2`, `D023.1` | The identified object is the column of chiral trees in the Cayley parametrization, in the specified order used by the disk source. |
| `PionProjection.projectedTree` | `P010.2`, `P010.3`, `P019.1`, `P034.1`, `P035`, `D019`, `P036`, `P046`, `D027` | The common polarization of the two trace legs, the momentum-copy space, and the two equally split boundary legs specify which ordered Yang–Mills trees enter the projection. |
| `PionProjection.projectedTree` | `P038`, `D020`, `P043.1`, `D024.1`, `P190.1` | The identification accounts for the even-multiplicity phase relating the projected trees to the Cayley chiral trees, and for the overall factor of four when both external waves are restored from half normalization. |
| `PionProjection.projectedTree` | `D104.3`, `P181`, `D105`, `P183`, `D107`, `P184`, `D108` | The Cachazo–He–Yuan (CHY) formula represents the tree amplitude as an integral localized by the scattering equations. The matrices, reduced Pfaffian, and measure normalization identify the integral with the ordered projected tree. |
| `YMEYM.ChiralAction.treeSum` | `P005`, `D002`, `P059.1`, `P059.2`, `D036`, `F001` | The local source action and the external-wave convention in Cayley coordinates fix the four directed derivatives, source vertices, and exchange diagrams. Together these specify the sum of ordered trees. |
| `PionProjection.HiddenZeros.F` | `P007.3` | The field redefinition and alternating quartic vertices in the literature identify the Cayley and finite-vertex descriptions of the same chiral source. |

`PionProjection.regularContract` concerns formal trees on the projection's common regular domain, defined by `PionProjection.commonRegular`. `PionProjection.endpointContract` treats the equal-split endpoint. The formal results for the local source use the defined `treeSum` and vertex coefficients. The choices of polarization and the action described in the table identify their physical counterparts. [Projection statements](../lean/YMEYM/PionProjection.lean) · [Chiral action definitions](../lean/YMEYM/ChiralAction.lean)

### Contact terms, soft shifts, and hidden zeros

| Lean object | Stable row ID | How the manuscript uses the identification |
|---|---|---|
| `YMEYM.EndgameFrame262.ContactRep` | `P104`, `D064`, `P105.2` | The difference between the algebraic disk source and the local chiral tree is identified with the contact remainder. The manuscript first checks the cancellation of the residues, then applies the soft zeros to a polynomial representative of this remainder. |
| `PionProjection.SoftShift.sh` | `P119.1`, `P119.2`, `D074`, `P120.1` | Each leg is rescaled to $(1-a_i z)p_i$. Along the common momentum-conserving shift, the soft point for each leg supplies a root for the polynomial degree argument. |
| `PionProjection.SevenVertex.dV7` | `P121.2`, `P217`, `D122` | The second-order singlet soft zero of the specified seven-point local contact vertex explains why the uniqueness proof distinguishes the second-order and third-order conditions. |
| `PionProjection.HiddenZeros.Skinny` | `P142.2`, `D088`, `P143` | The zero-charge and nonadjacent pairing conditions in a specified cyclic ordering fix the kinematic meaning of the hidden zero associated with one leg. |
| `PionProjection.HiddenZeros.T3` | `P147`, `D090` | The three odd blocks determine the possible locations of the source branch. The identification gives the propagator and one-point value for ordinary currents and currents with a source. |
| `PionProjection.HiddenZeros.Rectangle` | `P151`, `D093`, `F004.1` | Two separating legs determine the open arcs $A,B$. All cross-arc $s_{ab}$ and all individual source charges $t_a$ on arc $A$ vanish. |
| `PionProjection.HiddenZeros.X7`, `PionProjection.HiddenZeros.Y7`, `PionProjection.HiddenZeros.f4` | `P159`, `D097` | The two channel invariants are $s_{123}$ and $s_{612}$. At $t_1=t_2=0$ both source vertices give $V_{\phi,4}=t_3t_4t_5t_6/12$. These are the quantities denoted by `X7`, `Y7`, and `f4` in Lean. |

The regular representative of the contact term, the common soft shift, the seven-point witness, and the proved hidden zeros each have a domain specified by their theorem statements. The concordance links them to results including `openPolynomialContact`, `commonShiftContract`, `seven_vertex`, `skinnyZero`, `rootedIdentity`, `twoPionArc`, and `sevenCompact`. Of these, `YMEYM.ContactAssembly269.openPolynomialContact` is a library theorem outside the 93 frozen statements. The other six are among the comparison targets. The choices and normalizations above give the physical interpretation of the definitions. [Concordance](paper-lean-cas.csv)

The rows P108.2, D066, and P109.1 for Eq. (3.52), and P187.1 for Appendix A.1, also include object identifications. The first three rows cover a proved bilinear contraction identity, and P187.1 covers proved Pfaffian linear algebra. All four are classified as **Proved in Lean**. The assembly theorem for Appendix A.1 explicitly assumes that the bare tree is independent of the choice of trace legs. `tracePairWitness` proves this condition using a tree identity established in the library for a symmetric metric. The CHY representation explains the trace-leg independence of the same physical amplitude in the manuscript.

## Scope of the CAS checks

The 44 rows labeled **Checked in both CAS** record exact SymPy and Wolfram calculations used for low-point expansions, normalizations, period coefficients, or other stated evaluations and comparisons. The checks cover canonical polynomial coefficients or finite samples with explicit denominator conditions. The concordance gives the supporting step and its relation to the Lean proof for each row. The Lean proofs use their stated mathematical hypotheses, and the CAS outputs supply separate evidence. For arbitrary multiplicity, see the corresponding mathematical arguments and Lean declarations. The coverage table retains the `round8` prefix in its filename. [Exact calculations](../cas/README.md) · [Calculation coverage](../cas/round8-coverage.md)

Use both the **Cross-CAS record** and **Evidence location and name** columns to locate the evidence. The first identifies symbolic or numerical checks. The second locates the declarations, calculations or published sources used for the claim. The equation table uses the same labels and stable row IDs as the concordance. For example, D112 gives the four-point period coefficient. The seven- and nine-point calculations have separate replay instructions. [Equation table](../cas/paper-equations.tsv) · [Six pions and a singlet](../cas/scalar14/README.md) · [Seven-point examples](../cas/scalar_examples/README.md) · [Nine external states](../cas/qtds70/README.md)

### Pfaffian and hyperplane samples

- **Reduced Pfaffian (P187.1, `check_23`).** The kernel of a matrix is the vector space it maps to zero. In the original six- and eight-point samples with kernel dimension 4, the generator drew the coefficients of the linear combination anew for each component, placing $x,y$ outside the kernel. At rank $n-4$, deleting two rows and columns gives zero Pfaffians, so both sides vanish. These two samples are degenerate. Rechecking the same matrices with actual kernel vectors in both systems tests the degenerate branch of the identity. The nondegenerate evidence includes three examples with kernel dimension 2 and three scattering solutions. The checks also cover 261 ways of deleting two rows and columns in the projected matrices and three negative controls. In Lean, `PionProjection.TracePair.minorIdentityContract` includes the kernel conditions among its hypotheses. `PionProjection.TracePair.reducedPfaffianContract` proves deletion independence of the reduced Pfaffian when the scattering equations hold. [Pfaffian review](../cas/check23-reviewed.md)
- **Denominator-cleared difference and hyperplane (P188.3, part 4 of `check_22`).** Among the original 11 paths, the two sample tables for the four-point case $I=(1,2)$ are proportional, so the endpoint is the zero table with $s_{12}=s_{23}=0$. The path is a ray through the origin and provides a sample at the intersection of two channels. The added four-point path meets a single channel at $s_{12}=0,s_{23}=1$. Along $s_{12}=t$, both trees equal $1+t$. SymPy and Wolfram independently calculate the phase-adjusted difference $Y_n-(-1)^{n/2}A_n$ along each path and obtain the same exact zero rational function. The finite cut samples corroborate the hypothesis of the divisibility theorem. These zero values are compatible both with vanishing only on the hyperplane and with vanishing everywhere. `YMEYM.LinearDivisorCriterion255.dvd_of_vanish_on_hyperplane` proves the general criterion for divisibility by a linear form. The sample-domain record retains the original `round8` filename prefix. [Sample-domain check for check_22](../cas/round8-check22-domains.json)

## The wide-rectangle hidden-zero conjecture

The conjecture for wider rectangles at arbitrary multiplicity is the sole proposition marked **Not formalized**. Its identifiers are H18 in the archived statement and P158.4 in the concordance. The statement is over a characteristic-zero field with an even number of legs $r\ge 6$ and an open-arc parameter satisfying $1\le a$ and $a+3\le r$. The pairing table is symmetric with zero diagonal (`IsTable`), the required channel denominators are nonzero (`Regular`), and `Rectangle` imposes the rectangular zero conditions. The conjecture is that the source function $F$ vanishes at these kinematic points. The proved two-leg arc theorem, symbolic calculations for particular wider rectangles, and rational samples with up to 14 pions each have their stated scopes. The conjecture remains open, and the downstream theorems use their own stated hypotheses without assuming it. The statement file retains the `batch2` prefix in its filename. [Archived statement of the conjecture](contracts/batch2-statements.lean.txt)
