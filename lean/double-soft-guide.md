# Adjacent double-soft limit of the Cayley amplitude

Take the cyclic word \((l,M,r,a,b)\), amputated at \(b\), with \(a=Xp\), \(b=Xq\). The hard legs follow a conserving on-shell recoil. In the paper's notation \(k_L=r\) is adjacent to \(a\), and \(k_R=l\) is adjacent to \(b\). All theorem names below belong to `PionProjection.DoubleSoft`. The types and the definitions used in their statements are in [DoubleSoftContract.lean](YMEYM/DoubleSoftContract.lean).

| Paper step | Lean theorem | Content |
| --- | --- | --- |
| Leading soft operator | `a1` | Rewrites the multiplicative term as \(1-W_L-W_R\) and proves the angular direction is tangent and antisymmetric. |
| Orbital generator in components | `a1Components` | Contraction of the two soft momenta with the antisymmetric generator gives the stated direction after raising the derivative index with the inverse metric. |
| Collinear substitution | `a2` | The two operators vanish for \(p=xQ,q=yQ\) on their stated domain, including the equal split. |
| Regular endpoint | `a3` | The cyclic formulation of the nonzero channel conditions agrees with the positional formulation used by the recursion. |
| Analytic on-shell input | `a3Taylor` | Taylor expansion of a real or complex analytic recoil supplies the formal on-shell data. |
| Exceptional propagators | `g1` | The two exceptional root terms carry \(W_L,W_R\). The remaining contribution through first order equals the negative of the hard numerator with \(l\) shifted by \(a\). |
| General adjacent double-soft formula | `g2` | For each choice of amputated hard leg, the leading operator and the two orbital derivatives give the expansion through first order. |
| Collinear specialization | `chain` | The collinear path satisfies the general domain conditions, kills both operators and selects the split Cayley amplitude. |
| Advisor's implication | `advisorChain` | Applying G2 and the collinear specialization gives the \(X^2\) factor of the split amplitude. |
| Coupling convention of Ref. 13 | `ref13Normalization` | The Cayley numerator acquires \(c^{\lfloor(|w|-1)/2\rfloor}\), with \(c=1/(2F^2)\). |
| Soft-operator convention of Ref. 13 | `ref13Operator` | Expands the rational soft weight at scale \(t\) and gives the exact quadratic remainder. |

For G2, choose the same hard root for the recoiling numerator and both directional derivatives. With four hard legs the frozen witness W gives a spurious first-order residual of \(31/7\) if different roots are used. The formal remainder belongs to \(X^2 K[[X]]\). Passing back to an asymptotic estimate for analytic amplitudes uses the paper's analytic argument.

On the two single-soft axes one can work with nonvanishing individual neighbor pairings. For the regular part of the tree the constant coefficient is fixed and the linear coefficient varies affinely along a change in the soft splitting at fixed \(p+q\). Two regular auxiliary splittings determine those coefficients at the requested splitting, including when an individual pairing vanishes. The two physical units \(k_L\cdot(p+q)\) and \(k_R\cdot(p+q)\) stay in the domain throughout.

The [machine-readable root manifest](double-soft-manifest.json) records the owner module, frozen type, universes and transitive axioms for each theorem. The [exact CAS checks](../cas/general_soft/frozen_witnesses/README.md) reconstruct W, Ws, the nine negative controls and a recoil with a vanishing individual pairing.
