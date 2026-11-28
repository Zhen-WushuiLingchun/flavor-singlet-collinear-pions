# PionToolkit

PionToolkit gives eight focused imports from the [scalar amplitude library](../README.md). Each entry point re-exports an existing module under its original declaration names. The Lake package uses the local `../lean` dependency.

## Choose an import

| Research question | Import | Core declaration | Data to provide | Project modules / lines |
| --- | --- | --- | --- | ---: |
| After two shifted tree ansatzes agree on simple residues, is their difference a degree-bounded contact polynomial? | [`PionToolkit.Poles`](PionToolkit/Poles.lean) | `YMEYM.polynomial_of_zero_residues` | Channel roots, a common-denominator numerator difference, residue checks, and a degree bound. | 1 / 105 |
| Do the soft zeros in an all-line scalar bootstrap fix the remaining contact ambiguity? | [`PionToolkit.Soft`](PionToolkit/Soft.lean) | `YMEYM.SoftUniqueness.eq_zero_of_natDegree_lt_sum_weights` | A polynomial difference, distinct soft points, their orders of vanishing, and a degree bound. | 1 / 211 |
| Does a numerator that vanishes on the regular part of a multivariate cut belong to the cut ideal? | [`PionToolkit.GenericCuts`](PionToolkit/GenericCuts.lean) | `YMEYM.GenericCutCancellation.mem_of_forall_aeval_eq_zero_on_regularLocus` | A prime cut ideal, a multiplier defining the regular locus, and a vanishing proof on that locus. | 1 / 209 |
| How do phase factors combine in a cubic expansion of a color-ordered monodromy relation? | [`PionToolkit.TruncatedPhase`](PionToolkit/TruncatedPhase.lean) | `YMEYM.TruncatedPhase095.q4_add` | A characteristic-zero coefficient field and two scalar phase weights. | 1 / 311 |
| Does a split into odd consecutive blocks give a decreasing word-length measure for a tree recursion? | [`PionToolkit.OddSplits`](PionToolkit/OddSplits.lean) | `YMEYM.ArcOddSplits20261015.length_add_two_le_of_mem_oddSplits` | A word, a partition from `oddSplits`, and a block in that partition. | 1 / 227 |
| Can a formal kinematic deformation given by pairwise invariants be realized by vectors in a fixed bilinear space? | [`PionToolkit.Gram`](PionToolkit/Gram.lean) | `YMEYM.FixedMetricSeriesGram208.seriesMetric_eq_gram` | A symmetric power-series Gram table and the pair of labels to evaluate. | 10 / 3,364 |
| What are the constant and linear coefficients of an inverse propagator along a regular soft path? | [`PionToolkit.SoftJets`](PionToolkit/SoftJets.lean) | `YMEYM.CayleyTwoJet.Jet.inv` | A Laurent series with a power-series representative and a nonzero constant coefficient. | 12 / 4,971 |
| Does a squarefree edge count with a prescribed incidence in a color-ordered cycle come from a single directed arc? | [`PionToolkit.CyclicArcs`](PionToolkit/CyclicArcs.lean) | `YMEYM.CycleArcCombinatorics20261014.squarefree_proper_charge_is_arc` | A nonempty cycle, edge multiplicities of proper positive degree, and the endpoint charge equation. | 14 / 2,698 |

Counts include the transitive project sources under `lean/` and all their physical lines. Each toolkit entry adds one import file. Lean and Mathlib are outside these counts. The truncated-phase module imports `Mathlib`.

## Use in a Lake project

Copy the [pinned toolchain file](lean-toolchain) to the client project. The package uses Lean `v4.35.0-rc3` and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. For a client next to a checkout of `flavor-singlet-collinear-pions`, use this `lakefile.toml`. Adjust the dependency path relative to the client root as needed.

```toml
name = "ToolkitClient"
defaultTargets = ["ToolkitClient"]

[[require]]
name = "PionToolkit"
path = "../flavor-singlet-collinear-pions/toolkit"

[[lean_lib]]
name = "ToolkitClient"
```

Save the following as `ToolkitClient.lean` and run `lake update` followed by `lake build`.

```lean
import PionToolkit.Poles

open Polynomial

example (s : Finset ℚ) (p : ℚ[X])
    (h : ∀ a ∈ s, YMEYM.simpleResidue s p a = 0) :
    YMEYM.channelDenominator s ∣ p :=
  YMEYM.channelDenominator_dvd s p h
```

From `toolkit/`, `lake build` builds all eight entry points. To target only the pole entry point and check its example file, run the following commands.

```sh
lake build +PionToolkit.Poles:olean
lake env lean --trust=0 -DwarningAsError=true examples/Poles.lean
```

Run `python check_examples.py` from `toolkit/` after building all eight entry points to check every example and counterexample and print its transitive axioms. [Example audit script](check_examples.py)

## Assumptions and examples

**Poles.** Over a field `K` with decidable equality, take a finite set `s` of roots, numerator `p : K[X]`, and natural number `d`. Require `simpleResidue s p a = 0` at each root `a` and `p.natDegree <= s.card + d`. Then `p` factors as `channelDenominator s * q` with `q.natDegree <= d`. At any `z` outside `s`, `p.eval z / (channelDenominator s).eval z = q.eval z`. The example uses roots `-3` and `5` with a cubic numerator bound. The counterexample uses `X + 3`, whose value `8` at the second root obstructs cancellation. [Example and counterexample](examples/Poles.lean)

**Soft.** Over a field `K`, take a finite index type `iota`, an injective family `a : iota → K`, natural weights `w i`, and a polynomial `p : K[X]`. Require divisibility by every `(X - C (a i)) ^ (w i)` and `p.natDegree <= d < sum_i w i`. Then `p = 0`. The example uses double roots at `-2` and `3` and a degree bound of `3`. At degree `4`, the product of the two double factors gives a nonzero counterexample. [Example and counterexample](examples/Soft.lean)

**Generic cuts.** Over an algebraically closed field `K` with a finite variable type `sigma`, take a prime ideal `I` of `MvPolynomial sigma K` and polynomials `g` and `P`. Require `g ∉ I` and `P(x) = 0` at every `K`-point of `zeroLocus K I` where `g(x) ≠ 0`. Then `P ∈ I`. The example uses the zero ideal in two variables and excludes one coordinate hyperplane. With `g = 0`, even the nonzero constant `1` passes the vacuous pointwise test. [Example and counterexample](examples/GenericCuts.lean)

**Truncated phase.** Over a characteristic-zero field `K`, `q4 K w` is the class of the cubic exponential polynomial with scalar weight `w` in `K[X]/(X^4)`. For any `u v : K`, the theorem gives `q4 K (u + v) = q4 K u * q4 K v`. The example composes `3/2` and `-2/3` to get `5/6`. At `X = 1`, the untruncated product evaluates to `2747/1296`, and the cubic polynomial for the sum of the weights evaluates to `2951/1296`. [Example and counterexample](examples/TruncatedPhase.lean)

**Odd splits.** For any label type `alpha`, choose `p ∈ oddSplits w` and a block `b ∈ p`. A listed partition consists of consecutive nonempty blocks, with an odd block count of at least three and odd length for each block. The theorem gives `b.length + 2 <= w.length`. The example splits `[11, 4, 11, 6, 3]` into blocks of lengths `3, 1, 1`. Applying the bound to the ordinary one-block split of the same word would require `7 <= 5`. [Example and counterexample](examples/OddSplits.lean)

**Gram.** Over a characteristic-zero field `K`, take a finite label type `iota` with decidable equality and a table `g : Matrix iota iota (PowerSeries K)` with `g i j = g j i` for all labels. The vectors `seriesLeg g i` and `seriesLeg g j` pair to `g i j` in the fixed split space with two coordinates per label. The rational example uses zero diagonal and off-diagonal entries `3 + X`. For an asymmetric table with opposite entries `6` and `0`, the pairing has constant coefficient `3`, which differs from the specified entry `6`. [Example and counterexample](examples/Gram.lean)

**Soft jets.** Over a field `K`, require `Jet x a b` for a Laurent series `x` and coefficients `a b : K`, and require `a ≠ 0`. The jet gives a power-series representative of `x` with constant coefficient `a` and linear coefficient `b`. The theorem gives a jet for `x⁻¹` with coefficients `a⁻¹` and `-b * a⁻¹ * a⁻¹`. The example inverts `3 + 5X` over the rationals to get coefficients `1/3` and `-5/9`. The counterexample proves that `5X` has jet `(0, 5)` and its reciprocal admits no regular jet. [Example and counterexample](examples/SoftJets.lean)

**Cyclic arcs.** For `h : Nat` with `[NeZero h]`, let `d : Fin h →₀ Nat` count directed edges from each position to its successor. Require `0 < degree d < h`, `d i <= 1` at all positions, and `incidence d = endpoint a b` for `a b : Fin h`. The endpoint vector is the unit charge at `a` minus the unit charge at `b`. Then `a ≠ b`, `d` is the directed arc starting at `a` with length `degree d`, and its end is `b`. The example takes edges `6 → 0` and `0 → 1` on `Fin 7`. The squarefree full loop has length `7`, outside the strict bound, and carries the zero net incidence of coincident endpoints. [Example and counterexample](examples/CyclicArcs.lean)

## Verification

All eight core declarations occur in the complete library export with SHA-256 `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`. Lean default, Lean paranoid, Lean4Lean, con-leche, and con-ron accepted that export. Nanoda ran out of memory before reaching a verdict. The official Comparator matched the 93 manuscript statements in its separate target list. [Library verification](../verification/final-93.json)

The toolkit receipt records the fresh isolated Lake build with `--trust=0`, the commands in this guide, and the axiom audits for each positive example and proved counterexample. The selection record gives the individual declaration provenance and the candidates considered. [Toolkit verification](verification.json) · [Selection record](selection.md)

### Inherited warnings

Warnings are errors for the toolkit's own Lean modules and when checking its examples. The build commands above use the toolkit's package settings so dependencies compile with their original warning severity. A separate diagnostic build with Lake's global `--wfail` flag exited with status `1` because that flag also promotes dependency warnings. [Lake configuration](lakefile.toml)

| Entry point | Total | Deprecated lemmas | Unused simp arguments | Unused section variables | Tactic style |
| --- | ---: | ---: | ---: | ---: | ---: |
| Poles, Soft, GenericCuts, TruncatedPhase, OddSplits (each) | 0 | 0 | 0 | 0 | 0 |
| Gram | 27 | 25 | 0 | 2 | 0 |
| SoftJets | 40 | 36 | 0 | 0 | 4 |
| CyclicArcs | 47 | 17 | 19 | 11 | 0 |

The cold build reported 89 distinct inherited diagnostics. Counts are per entry point's transitive project imports, so a warning in a shared module can appear in more than one row. The diagnostics cover deprecated conditional rewrites (`if_pos`, `if_neg`, `if_true`, `if_false`, `dif_pos`, `dif_neg`), unused arguments or variables, and a suggestion to simplify `<;>` sequencing. The original proof terms for the eight core declarations are covered by the accepted library export. [Warning details](verification.json)

## Using the v1.20 companion

Use separate Lake workspaces for `PionToolkit` and `collinear-disk-amplitudes`, the v1.20 companion to the earlier paper. Their Lean libraries share 486 `YMEYM` module names. Of those, 460 match byte for byte and 26 have different source bytes. [Module overlap](companion-module-overlap.json)
