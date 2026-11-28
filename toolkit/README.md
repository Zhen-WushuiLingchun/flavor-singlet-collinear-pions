# PionToolkit

PionToolkit gives five focused imports from the [scalar amplitude library](../README.md). Each entry point re-exports an existing module under its original declaration names. The Lake package uses the local `../lean` dependency.

## Choose an import

| Research question | Import | Core declaration | Data to provide | Project modules / lines |
| --- | --- | --- | --- | ---: |
| After two shifted tree ansatzes agree on simple residues, is their difference a degree-bounded contact polynomial? | [`PionToolkit.Poles`](PionToolkit/Poles.lean) | `YMEYM.polynomial_of_zero_residues` | Channel roots, a common-denominator numerator difference, residue checks, and a degree bound. | 1 / 105 |
| Do the soft zeros in an all-line scalar bootstrap fix the remaining contact ambiguity? | [`PionToolkit.Soft`](PionToolkit/Soft.lean) | `YMEYM.SoftUniqueness.eq_zero_of_natDegree_lt_sum_weights` | A polynomial difference, distinct soft points, their orders of vanishing, and a degree bound. | 1 / 211 |
| Does a numerator that vanishes on the regular part of a multivariate cut belong to the cut ideal? | [`PionToolkit.GenericCuts`](PionToolkit/GenericCuts.lean) | `YMEYM.GenericCutCancellation.mem_of_forall_aeval_eq_zero_on_regularLocus` | A prime cut ideal, a multiplier defining the regular locus, and a vanishing proof on that locus. | 1 / 209 |
| How do phase factors combine in a cubic expansion of a color-ordered monodromy relation? | [`PionToolkit.TruncatedPhase`](PionToolkit/TruncatedPhase.lean) | `YMEYM.TruncatedPhase095.q4_add` | A characteristic-zero coefficient field and two scalar phase weights. | 1 / 311 |
| Does a split into odd consecutive blocks give a decreasing word-length measure for a tree recursion? | [`PionToolkit.OddSplits`](PionToolkit/OddSplits.lean) | `YMEYM.ArcOddSplits20261015.length_add_two_le_of_mem_oddSplits` | A word, a partition from `oddSplits`, and a block in that partition. | 1 / 227 |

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

From `toolkit/`, `lake --wfail build` builds all five entry points. To build only the pole entry point and check its example file, run the following commands.

```sh
lake --wfail build +PionToolkit.Poles:olean
lake env lean --trust=0 -DwarningAsError=true examples/Poles.lean
```

## Assumptions and examples

**Poles.** Over a field `K` with decidable equality, take a finite set `s` of roots, numerator `p : K[X]`, and natural number `d`. Require `simpleResidue s p a = 0` at each root `a` and `p.natDegree <= s.card + d`. Then `p` factors as `channelDenominator s * q` with `q.natDegree <= d`. At any `z` outside `s`, `p.eval z / (channelDenominator s).eval z = q.eval z`. The example uses roots `-3` and `5` with a cubic numerator bound. The counterexample uses `X + 3`, whose value `8` at the second root obstructs cancellation. [Example and counterexample](examples/Poles.lean)

**Soft.** Over a field `K`, take a finite index type `iota`, an injective family `a : iota → K`, natural weights `w i`, and a polynomial `p : K[X]`. Require divisibility by every `(X - C (a i)) ^ (w i)` and `p.natDegree <= d < sum_i w i`. Then `p = 0`. The example uses double roots at `-2` and `3` and a degree bound of `3`. At degree `4`, the product of the two double factors gives a nonzero counterexample. [Example and counterexample](examples/Soft.lean)

**Generic cuts.** Over an algebraically closed field `K` with a finite variable type `sigma`, take a prime ideal `I` of `MvPolynomial sigma K` and polynomials `g` and `P`. Require `g ∉ I` and `P(x) = 0` at every `K`-point of `zeroLocus K I` where `g(x) ≠ 0`. Then `P ∈ I`. The example uses the zero ideal in two variables and excludes one coordinate hyperplane. With `g = 0`, even the nonzero constant `1` passes the vacuous pointwise test. [Example and counterexample](examples/GenericCuts.lean)

**Truncated phase.** Over a characteristic-zero field `K`, `q4 K w` is the class of the cubic exponential polynomial with scalar weight `w` in `K[X]/(X^4)`. For any `u v : K`, the theorem gives `q4 K (u + v) = q4 K u * q4 K v`. The example composes `3/2` and `-2/3` to get `5/6`. At `X = 1`, the untruncated product evaluates to `2747/1296`, and the cubic polynomial for the sum of the weights evaluates to `2951/1296`. [Example and counterexample](examples/TruncatedPhase.lean)

**Odd splits.** For any label type `alpha`, choose `p ∈ oddSplits w` and a block `b ∈ p`. A listed partition consists of consecutive nonempty blocks, with an odd block count of at least three and odd length for each block. The theorem gives `b.length + 2 <= w.length`. The example splits `[11, 4, 11, 6, 3]` into blocks of lengths `3, 1, 1`. Applying the bound to the ordinary one-block split of the same word would require `7 <= 5`. [Example and counterexample](examples/OddSplits.lean)

## Verification

All five core declarations occur in the complete library export with SHA-256 `423e75b386437b292b4f518363c0918d02091500245825f532e013cda65157d2`. Lean default, Lean paranoid, Lean4Lean, con-leche, and con-ron accepted that export. Nanoda ran out of memory before reaching a verdict. The official Comparator matched the 93 manuscript statements in its separate target list. [Library verification](../verification/final-93.json)

To check every example and counterexample locally, run `lake --wfail build` and then `python check_examples.py` from this directory. The script reports each declaration and its transitive axioms.

The toolkit receipt records the fresh isolated Lake build with `--trust=0` and warnings as errors, the positive examples and proved counterexamples, and their axiom audits. The selection record gives the individual declaration provenance and the candidates considered. [Toolkit verification](verification.json) · [Selection record](selection.md)

## Compatibility with the earlier toolkit

The old `AmplitudeToolkit` vendors 106 `YMEYM` modules. The current library shares 52 of those module names, and four have different source bytes. Use the two packages in separate Lake workspaces. The Poles, Soft, and GenericCuts source modules are byte-identical to their old counterparts. The TruncatedPhase and OddSplits source modules are new to the toolkit. The old `YMEYM.CayleyTrees` has an analogue of the shortening theorem. [Module overlap inventory](old-package-overlap.json)
