# Toolkit candidate selection

This review covers 21 candidates. Five are included, three are deferred after compiler warnings in their upstream import closures, and thirteen are left as direct imports from the scalar library. The decisions below concern toolkit admission.

Each closure counts distinct modules in the pinned `lean/` project and their physical source lines, including the module that defines the theorem. The counts exclude the toolkit facades and examples, Lean itself, and Mathlib. Older-package overlap means the same module name occurs in the v1.20 toolkit based on `b2d092905a3b14868e5ec5d0ffb951f3cdf32bc2`. The counts below distinguish byte-identical modules from names with different source bytes.

All 21 principal declarations occur as theorems in export `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`, checked against the declaration names in the export. Lean default, Lean paranoid, Lean4Lean, con-leche, and con-ron accepted the same export. Nanoda ran out of memory before reaching a verdict. The separate 93-interface comparison is recorded per candidate below. **Export membership** means the declaration occurs in the complete export, with zero matches by declaration or witness name in the frozen comparison map. **Compared** gives the exact name used for the separate comparison. The selected toolkit sources and new examples have their own build and audit evidence. [Release verification](../verification/final-93.json) and [frozen comparison map](../verification/frozen-targets-93.json).

## Included

These interfaces work on polynomials, phase weights, or words supplied by the caller. Their union comprises five upstream modules and 1,063 lines.

### Simple-pole cancellation (`PionToolkit.Poles`)

`YMEYM.polynomial_of_zero_residues` applies to a univariate numerator `p : K[X]` over `[Field K] [DecidableEq K]`. Supply the finite set `s` of distinct poles, whose monic factors give the denominator, a bound `d : Nat`, zero simple residues at every member of `s`, and `p.natDegree <= s.card + d`. The conclusion gives a polynomial quotient of degree at most `d` and identifies its value with the original ratio off `s`. Use this to prove that a shifted tree with cancelling residues leaves a contact polynomial. [Source](../lean/YMEYM/PoleRemoval.lean#L84).

Closure **1 module / 105 lines**. The older `YMEYM.PoleRemoval` is byte-identical. Verification **export membership**.

### Weighted soft zeros (`PionToolkit.Soft`)

`YMEYM.SoftUniqueness.eq_zero_of_natDegree_lt_sum_weights` works over `[Field K]` with `[Fintype iota]`. Supply an injective family `a : iota -> K`, natural weights `w`, a polynomial `p` divisible by `(X - C (a i)) ^ w i` at each index, and a natural `d` with `p.natDegree <= d < sum_i w i`. The result `p = 0` applies to contact-term uniqueness when a shifted numerator has enhanced soft zeros. [Source](../lean/YMEYM/SoftUniqueness.lean#L88).

Closure **1 module / 211 lines**. The older `YMEYM.SoftUniqueness` is byte-identical. Verification **export membership**.

### Vanishing on a prime cut (`PionToolkit.GenericCuts`)

`YMEYM.GenericCutCancellation.mem_of_forall_aeval_eq_zero_on_regularLocus` works over `[Field K] [IsAlgClosed K]` with `[Finite sigma]`. Supply an ideal `I` of multivariate polynomials with `[I.IsPrime]`, an exclusion polynomial `g` with `g` outside `I`, and a numerator `P` that vanishes at every `K`-point of the zero locus of `I` where `g` is nonzero. It proves `P` belongs to `I`. To use it on a factorization cut, establish the cut ideal and its primeness and supply regular-locus vanishing for all such points. [Source](../lean/YMEYM/GenericCutCancellation.lean#L62).

Closure **1 module / 209 lines**. The older `YMEYM.GenericCutCancellation` is byte-identical. Verification **export membership**.

### Truncated exponential phases (`PionToolkit.TruncatedPhase`)

`YMEYM.TruncatedPhase095.q4_add` takes two arbitrary weights in `[Field K] [CharZero K]` and identifies the product of their truncated exponentials with the exponential at their sum in `K[X]/(X^4)`. Use it to combine factors in a cubic low-energy expansion of a color-ordered monodromy relation. The same module gives `q4_neg_mul` in characteristic zero and `reduce_q4_eq_q3` over any field, via the quotient map to `K[X]/(X^3)`. [Source](../lean/YMEYM/TruncatedPhase095.lean#L113).

Closure **1 module / 311 lines**. Older-package overlap is zero. Verification **export membership**.

### Recursive bounds for odd splittings (`PionToolkit.OddSplits`)

`YMEYM.ArcOddSplits20261015.length_add_two_le_of_mem_oddSplits` takes a word over any type, an ordered partition `p` in `oddSplits w`, and a block `b` in `p`. The generator uses nonempty consecutive blocks, an odd number of blocks at least three, and odd length for every block. Then `b.length + 2 <= w.length`. This gives the strict decrease for an independently defined ordered tree-current recursion with odd arities. The consumer supplies the word, the split membership, and the block membership. [Source](../lean/YMEYM/ArcOddSplits20261015.lean#L146).

Closure **1 module / 227 lines**. Older-package overlap is zero. Verification **export membership**.

## Deferred after the upstream warning census

These three candidates met the mathematical reuse criterion. Their pinned closures emitted inherited Lean warnings during the isolated `--trust=0` trial, which allowed warnings so the full census could be collected. Those warnings exclude the candidates from the final configuration that treats warnings as errors. The release source and the existing export evidence still provide the original declarations.

### Fixed-metric realization of a series Gram table (`Gram`)

`YMEYM.FixedMetricSeriesGram208.seriesMetric_eq_gram` takes `[Field K] [CharZero K]`, a finite label type with `[Fintype iota] [DecidableEq iota]`, a symmetric matrix of power series, and two labels. It realizes the given pairings by explicit vectors in the split metric on `Sum iota iota`. A new soft deformation can supply its own symmetric table. A prescribed smaller ambient dimension would require a realization in that dimension. This closure emitted unused-section-variable warnings in the defining module and deprecation warnings in its Cayley dependencies. [Source](../lean/YMEYM/FixedMetricSeriesGram208.lean#L61).

Closure **10 modules / 3,364 lines**. Nine older modules are byte-identical. Verification **export membership**.

### Inversion of regular first jets (`SoftJets`)

`YMEYM.CayleyTwoJet.Jet.inv` takes `[Field K]`, a Laurent series `x`, and a `Jet x a b` witness, which supplies a power-series representative of `x` with constant and linear coefficients `a` and `b`. For `a != 0` the reciprocal has coefficients `a^(-1)` and `-b*a^(-2)`. It applies to a regular propagator along an independently chosen formal soft path. The defining module emitted tactic-sequencing warnings, and its Cayley dependencies emitted deprecation warnings. [Source](../lean/YMEYM/CayleyTwoJet.lean#L67).

Closure **12 modules / 4,971 lines**. Eleven older modules are byte-identical. Verification **export membership**.

### Incidence classification on a directed cycle (`CyclicArcs`)

`YMEYM.CycleArcCombinatorics20261014.squarefree_proper_charge_is_arc` takes `h : Nat` with `[NeZero h]`, finitely supported natural edge multiplicities `d` on `Fin h`, and two vertices `a,b`. Assume `0 < degree d < h`, `d i <= 1` at each edge, and signed incidence equal to `endpoint a b` (`+1` at the start and `-1` at the end, with cancellation when they coincide). It identifies `d` as the forward arc of length `degree d` from `a` to `b`, with distinct endpoints. A planar one-trace calculation can apply it to its own edge-count monomials. The import closure emitted deprecation, unused-section-variable, and unused-simp-argument warnings. [Source](../lean/YMEYM/CycleArcCombinatorics20261014.lean#L108).

Closure **14 modules / 2,698 lines**. Older-package overlap is zero. Verification **export membership**.

## Considered for direct library use

These thirteen candidates were evaluated from their declarations and published verification evidence. The toolkit build and example checks apply to the selected entries.

### Higher-multiplicity linear divisibility

`YMEYM.LinearDivisorCriterion255.pow_dvd_of_line_orders` works over `[Field K] [CharZero K]` with `[Fintype sigma] [DecidableEq sigma]`. Supply multivariate polynomials `ell, N, g` and a natural order `m`. Require `ell != 0`, zero constant coefficient, total degree at most one, and `ell` not dividing `g`. For every point `x` with `ell(x) = 0` and `g(x) != 0`, supply one direction `d` with `ell(d) != 0` such that the univariate polynomial `N(x + X*d)` is divisible by `X^m`. The conclusion `ell^m` divides `N` is useful for higher-order pole subtraction. The toolkit's two cancellation entries cover simpler problems with smaller closures. [Source](../lean/YMEYM/LinearDivisorCriterion255.lean#L346).

Closure **12 modules / 5,165 lines**. Nine older modules are byte-identical. Verification **export membership**.

### Equality of low-degree conserved Mandelstam classes

`YMEYM.GramPhysicalInjection.generic_equality` takes `[Field K] [CharZero K] [IsAlgClosed K]`, a leg index with `[Fintype iota] [LinearOrder iota]`, and a coordinate index with `[Fintype sigma] [DecidableEq sigma]`. Supply a symmetric bilinear matrix that is left-separating, `4 <= card sigma`, `4 <= card iota + 1`, and two Mandelstam polynomials of total degree at most `card sigma`. A component polynomial `g` must lie outside the shell ideal. The substitutions of the two polynomials must agree at every point of that shell with `g` nonzero. The conclusion is equality modulo the row ideal on `Option iota`. This can compare independent contact-term representations on the same massless conserving shell. Its complete closure already occurs in the older toolkit. [Source](../lean/YMEYM/GramPhysicalInjection.lean#L28).

Closure **34 modules / 7,152 lines**. All 34 older modules are byte-identical. Verification **export membership**.

### Pfaffian cofactors with two kernel vectors

`PionProjection.TracePair.minorIdentityContract` is general matrix algebra over `[Field K] [CharZero K]`. Supply even `n`, a matrix on natural labels with global skew symmetry and zero diagonal, two vectors in the kernel of its restriction to `1..n`, and two ordered pairs `1 <= i < j <= n` and `1 <= p < q <= n`. The identity cross-multiplies the signed Pfaffian minors with the corresponding two-vector wedges, including when a wedge vanishes. A new CHY-type formula can use it to compare deletion pairs. The omnibus supplement makes this a large import even for the ordering lemma `pf_move_insert` over a commutative ring. [Source](../lean/YMEYM/Round8PfaffianMinor.lean#L94) and [frozen type](../lean/YMEYM/Round8Supplement.lean#L70).

Closure **410 modules / 104,333 lines**. Of 48 older module names, `YMEYM.TensorGenerators275` differs. **Compared** as `CompanionVerification.PionProjection.TracePair.minorIdentityContract`.

### Phase of the projected reduced Pfaffian

`PionProjection.PfaffianPhase.pfaffian_phase` takes `[Field K] [CharZero K]`, even `n >= 4`, an ordered pair `1 <= i < j <= n`, a symmetric pairing table on natural labels, and distinct punctures on `1..n`. The mixed block is zero. The marked pair is isolated in the second block, which on the complementary labels is the negative of the first block. The theorem fixes the deletion sign for this block convention. The helper `reduced_phase_of_blocks` derives the final sign from the supplied block identities for even `n >= 4` over a field, with the same import closure. [Source](../lean/PfaffianPhase.lean#L344) and [frozen type](../lean/AlgebraAppendicesFrozen.lean#L72).

Closure **174 modules / 45,067 lines**. Of 14 older module names, `YMEYM.TensorGenerators275` differs. **Compared** as `CompanionVerification.PionProjection.PfaffianPhase.pfaffian_phase`.

### Two-leg rectangle zero of the source

`PionProjection.HiddenZeros.twoPionArc` uses `[Field K] [CharZero K]`, even `r >= 6`, a symmetric diagonal-zero invariant table on `Fin r`, and a starting index for a rectangle of width two. The charges on the first arc and every pairing across the two arcs must vanish, and all cyclic rotations must satisfy the proper odd-block denominator conditions in `RegularWord`. The conclusion is the vanishing of the manuscript's source function `F`. For another amplitude the graph of zero entries alone supplies no theorem identifying its value. [Source](../lean/YMEYM/HiddenZerosTwoRootConsequences.lean#L16), [frozen type](../lean/YMEYM/HiddenZerosFrozen.lean#L282), and [denominator conditions](../lean/YMEYM/DiskSource.lean#L93).

Closure **390 modules / 86,446 lines**. Of 14 older module names, `YMEYM.TensorGenerators275` differs. **Compared** as `CompanionVerification.PionProjection.HiddenZeros.twoPionArc`.

### Degeneration of cyclic rectangles

`PionProjection.HiddenZeros.rectangleDegenerationContract` is combinatorial on its stated table model. It takes `[Field K] [CharZero K]`, `r >= 4`, an arbitrary pair table `s` on `Fin r`, and an arc start `c`. With width one the rectangular conditions are equivalent to vanishing charge and nonneighbor pairings at `c % r`. With width `r - 3` they force all but at most three charges to vanish. A new planar pairing problem could supply the same cyclic charge and separator definitions. The existing definitions import the much larger frozen source module. [Source](../lean/YMEYM/HiddenZerosArc.lean#L46) and [frozen type](../lean/YMEYM/HiddenZerosFrozen.lean#L153).

Closure **173 modules / 44,547 lines**. Of 14 older module names, `YMEYM.TensorGenerators275` differs. **Compared** as `CompanionVerification.PionProjection.HiddenZeros.rectangleDegenerationContract`.

### Collinear double-soft suppression

`PionProjection.DoubleSoft.advisorChain` assumes `G2Contract` and `ChainContract`, then `[Field K] [CharZero K]` and coordinates with `[Fintype iota] [DecidableEq iota]`. Supply the symmetric metric, null split direction `Q`, split weight `z`, and a list of null hard power-series vectors `l :: (M ++ [r])` that sum to `-X Q`, with `M.length` even and at least two. `CayleySplitSoft.Physical` also requires nonzero endpoint pairings of both hard neighbors with `Q` and the positional channel inequalities and exclusions. The conclusion is an explicit `X^2` factor in the manuscript's split Cayley amplitude. A different tree generator needs its own identities for the soft operators and remainder. [Source](../lean/YMEYM/DoubleSoftChain.lean#L78), [frozen type](../lean/YMEYM/DoubleSoftContract.lean#L263), [path hypotheses](../lean/YMEYM/CayleySplitSoft.lean#L36), and [positional domain](../lean/YMEYM/CayleyCollinearDomain.lean#L36).

Closure **25 modules / 7,716 lines**. Eleven older modules are byte-identical. **Compared** as `CompanionVerification.PionProjection.DoubleSoft.advisorChain`.

### Half-normalized KLT polynomial endpoint

`YMEYM.V118TrustedContracts.klt_half_endpoint` takes a complex module with `[AddCommGroup V] [Module Complex V]`, `m > 0`, a symmetric bilinear form, `m + 1` null hard momenta and a null parent whose sum with them is zero, and two columns in `columns (m + 3)`. Four times the value of the specified continued polynomial at that equal-split endpoint equals the specified period multiplied by `zeta(2)`. A different KLT representation requires its own continuation and period dictionary. [Source and frozen type](../lean/YMEYM/V118TrustedContracts.lean#L105).

Closure **642 modules / 180,061 lines**. Forty-seven older modules are byte-identical. **Compared** directly as `YMEYM.V118TrustedContracts.klt_half_endpoint`.

### Equality of the disk table and equality of leg pairings

`YMEYM.GramTableDeterminacy256.mandelstam_eq_iff_legGram` takes `[Field K] [CharZero K]` and two `K`-modules with additive commutative groups, bilinear forms on them, two hard-leg maps and parents, and `h : Nat`. It equates equality of the two `h + 2` disk tables at all natural indices with equality of all pairings on their `Option (Fin h)` leg Gram tables. The hard and parent labels and the two half-parent entries come from the manuscript's fixed disk convention. An independent convention would need its own dictionary. [Source](../lean/YMEYM/GramTableDeterminacy256.lean#L1047).

Closure **313 modules / 72,564 lines**. Thirteen older modules are byte-identical. Verification **export membership**.

### Two-anchor Yang–Mills reduction

`YMEYM.PureDRTransport20261018.actual_two_anchors_eq_cayley` takes `[Field K] [CharZero K]` and coordinates with `[Fintype sigma] [DecidableEq sigma]`. Supply the diagonal metric and momenta, a duplicate-free word of even length at least four, two distinct anchor labels in that word, null external momenta, and momentum conservation. `CyclicYMReg` requires nonzero propagators for every consecutive channel of lengths 2 through `word.length - 2` in every cyclic rotation. The equality is tied to the amplitude and polarization embedding in this two-anchor reduction, so a different reduction needs a new dictionary. [Source and domain](../lean/YMEYM/DRCyclicAnchors20261018.lean#L46).

Closure **50 modules / 14,304 lines**. Of 16 older module names, `YMEYM.TensorGenerators275`, `YMEYM.TensorSeeds275`, `YMEYM.TensorSpecialization281Rel`, and `YMEYM.TensorSpecialization281Transfer` differ. Verification **export membership**.

### First jet of a Cayley numerator

`YMEYM.CayleyJetRecursion.numerator_jet` takes `[Field K]`, `[Fintype iota] [DecidableEq iota]`, an arbitrary label type, a metric matrix, and a label word. Supply Laurent families of momentum coordinates with a regular affine first jet in the scalar family parameter and fixed endpoint values. Require nonzero endpoint propagators for every consecutive odd block of length 3 through `word.length - 2`. This transfers such jets through the Cayley numerator recursion on a new word. Its closure contains the modules already observed to warn for `SoftJets`, and the result is tied to the Cayley generator. [Source and interval conditions](../lean/YMEYM/CayleyJetRecursion.lean#L152).

Closure **13 modules / 5,139 lines**. Eleven older modules are byte-identical. Verification **export membership**.

### Transport of Cayley amplitudes along field homomorphisms

`YMEYM.CayleyFunctorial.amplitude_map` takes `[Field K] [Field K']`, a ring homomorphism `K ->+* K'`, coordinates with `[Fintype iota] [DecidableEq iota]`, a metric matrix, and a momentum list. It transports the same Cayley calculation by mapping the metric and each momentum component. An independent Cayley calculation could use it for scalar extension. The identity uses totalized division and applies to arbitrary lists. A regular amplitude application must verify its propagator domain. This Cayley-specific candidate imports `YMEYM.ChiralAction`, which emitted warnings in the trial for another candidate. [Source](../lean/YMEYM/CayleyFunctorial.lean#L100).

Closure **4 modules / 2,506 lines**. Three older modules are byte-identical. Verification **export membership**.

### Eight-point rectangle zero of the source

`PionProjection.HiddenZeros.wideEight` takes `[Field K] [CharZero K]`, a symmetric diagonal-zero table on `Fin 8`, an arc start, and a rectangular width of three or four. The corresponding arc charges and cross entries vanish and all cyclic rotations satisfy the proper odd-block denominator conditions. The conclusion fixes the manuscript's source function `F` and its multiplicity. A different source or multiplicity needs a separate vanishing proof. [Source](../lean/YMEYM/HiddenZerosEight.lean#L7), [frozen type](../lean/YMEYM/HiddenZerosFrozen.lean#L288), and [denominator conditions](../lean/YMEYM/DiskSource.lean#L93).

Closure **363 modules / 83,064 lines**. Of 14 older module names, `YMEYM.TensorGenerators275` differs. **Compared** as `CompanionVerification.PionProjection.HiddenZeros.wideEight`.
