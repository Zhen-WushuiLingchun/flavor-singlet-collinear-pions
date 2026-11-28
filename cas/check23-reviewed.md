# Deletion independence of the Pfaffian in Appendix A.1

Concordance row P187.1 links this record to deletion independence of the reduced Pfaffian in Appendix A.1. SymPy 1.14.0 computes the signed Pfaffian minors by first-row expansion and directly multiplies the matrices by the vectors. Wolfram 15.0.1 computes the Pfaffians of the same matrices by skew-symmetric elimination. The two systems compare exact rational values term by term. [Full comparison](check23-reviewed.json) · [SymPy replay](qualify_pfaffian.py) · [Wolfram replay](wolfram/check23_wolfram.wl)

| Check | Exact result | What it tests |
|---|---|---|
| Original six- and eight-point matrices with kernel dimension 4 | At six points the first components are `(Mx)₁=−2838/37` and `(My)₁=50562/259`. At eight points they are `−164374/1023` and `−158179/3069`. | The original script draws the linear combination coefficients separately for each component, resulting in x and y outside the kernel. At rank n−4, every Pfaffian obtained by deleting two rows and columns vanishes, so both sides vanish identically. Both samples are degenerate. |
| Same six- and eight-point matrices with two actual kernel basis vectors | Every component satisfies `Mx=My=0`, the exterior product of the two vectors is nonzero, and the minors vanish. | Degenerate branch of the identity with the kernel hypotheses satisfied. |
| Four-, six-, and eight-point matrices with kernel dimension 2 | Both vectors are independent and in the kernel. At least one signed minor is nonzero in each sample, and every cross-product difference vanishes. | Nondegenerate witnesses for the minor identity. |
| Four-, six-, and eight-point scattering solutions | All 6, 15, and 28 deletions give `−2/5`, `−782/3185`, and `−397/3600`, respectively. | Nondegenerate witnesses for deletion independence of the reduced Pfaffian. |
| Projected Ψ | There are 36 four-point and 225 six-point tests, 261 in all. For each pair of trace legs, every deletion gives the same normalized reference value. | An additional 21 reference values are recorded separately from the 261 tests. |
| Three negative controls | Breaking the scattering equations or momentum conservation produces fifteen distinct values from fifteen deletions. Moving y out of the kernel produces a nonzero cross-product difference. | Tests the scattering-equation, conservation, and kernel-vector hypotheses. |

The original `check_23` script and its saved output are in `frozen/batch3-supplement/`. Their hashes appear under `frozen_original` in the full comparison. This record covers the finite samples above. For arbitrary even n, see `MinorIdentityContract` and `ReducedPfaffianContract`.
