# Six pions and a massless singlet

This calculation checks the six-pion case of Eq. (1.1) in the single-trace tree sector, with one insertion of the local chiral singlet interaction. The disk side uses eight open-string slots before the massless pair is identified with the singlet. The code takes all momenta outgoing, uses $s_{ij}=2k_i\cdot k_j$, sets $k_7=k_8=P/2$ on the disk side, and strips the couplings and overall phase as in the paper. See `eq:disk-period-expansion`, `eq:disk-cubic-weight`, `eq:cayley`, `eq:scalar-source-vertex-four` and `eq:scalar-source-vertex-six`. [Manuscript binding](../../docs/paper-binding.json)

The symbolic calculation uses the fixed pion word $(1,2,3,4,5,6)$. Its 120 columns have the disk ordering $(1,\rho,7,8)$, where $\rho$ ranges lexicographically over permutations of $2,\dots,6$. The free coordinates are the fourteen pair invariants among the six pions other than $s_{56}$. Use $s_{56}=-\sum_{(i,j)\ne(5,6)}s_{ij}$ and $s_{iP}=-\sum_{j\ne i}s_{ij}$. The proof uses the rational-function field over these coordinates before any restriction to four-dimensional Gram matrices. Its domain excludes the zeros of all propagator factors in the generated Cayley trees and singlet exchanges.

## Replay from the definitions

Run from the repository root with Python, SymPy and a native Wolfram kernel reachable through `wolframscript`. The recorded run used Python 3.13.5, SymPy 1.14.0 and Wolfram 15.0.1. Pick an unused output directory and use relative command paths.

```text
python -B cas/scalar14/build_inputs.py --out replay-001/inputs
python -B cas/scalar14/sympy_h3.py --inputs replay-001/inputs --out replay-001/sympy
wolframscript -local -file cas/scalar14/wolfram_samples.wls replay-001/inputs replay-001/wolfram.json
python -B cas/scalar14/compare.py --inputs replay-001/inputs --sympy replay-001/sympy --wolfram replay-001/wolfram.json --out replay-001/comparison.json
```

After interruption, add `--resume` to the first or second command with the same output directory. The period generator authenticates its completed node batches. SymPy authenticates completed stages against the input bytes, program bytes, dependency versions and preceding stage. Native Wolfram evaluates the five short cases in one invocation. The comparison program reads the recorded coefficients and values after both replays have supplied completed outputs. [Execution receipt](replay-receipt.json)

## Inputs and their generators

| Input or derived data | Definition and replay entry |
| --- | --- |
| Canonical $P_2$ row | [build_inputs.py](build_inputs.py) evaluates the ordered Berends–Giele currents through weight two and multiplies $Z^{[2]}$ by the directed Kawai–Lewellen–Tye kernel $S$. The paper establishes that $P_2=Z^{[2]}S$ is homogeneous quadratic. The script therefore recovers the coefficients from 231 exact evaluations in the 20 generic eight-input coordinates. It eliminates $s_{17}$ by the sum constraint on the first seven legs, checks the leading identity $Z^{[0]}S=I$ on the fixed row, and checks the reconstructed row at two additional exact points. The Wolfram and SymPy amplitude programs share the resulting polynomial input. |
| Five exact Gram matrices | [build_inputs.py](build_inputs.py) specifies the seeds and produces two rank-four matrices from conserved null bispinors and three rank-six matrices by assigning the fourteen free invariants directly. |
| Cayley graphs, $H_3$ and singlet trees | [sympy_h3.py](sympy_h3.py) uses the ordered Cayley vertex and current, the equal-split cubic weight $2(K_3+K_1P_2/6)$, and the ordered four- and six-pion singlet vertices. It generates all 120 graph lists, their weight polynomials, one contact polynomial and six exchange terms. |
| Propagator factors and division data | [sympy_h3.py](sympy_h3.py) normalizes each linear factor to be monic and groups the weighted sum minus the singlet amplitude by denominator. Lexicographic polynomial division lowers the number of poles in each group. The script checks the quotient identity and zero remainder at every step and the final polynomial remainder. |
| Exact values at the five points | Both engines evaluate all 120 hard words beginning with leg 1 by relabelling. [wolfram_samples.wls](wolfram_samples.wls) assembles the Cayley and disk sides directly at the points and obtains the singlet contact polynomials from the cyclic matrix expansion of $U^{-1}\partial U$. [sympy_h3.py](sympy_h3.py) specializes the generated symbolic polynomials and graph sums. |

The recorded symbolic outputs cover 2,520 Cayley graphs, 120 $H_3$ polynomials and 201 divisions. The final difference in the rational-function field is zero. The recorded sample outputs contain 600 exact values with zero disk-minus-chiral residuals in each engine. The Wolfram replay has sample scope. The input polynomials and the comparison data are included. [Period input](inputs/canonical-p2.wl) · [Gram fixtures](inputs/hard-grams.json) · [Generated graph and row polynomials](recorded/h3-reconstruction.json.gz) · [Division data](recorded/h3-chiral-certificate.json.gz) · [Wolfram sample data](recorded/wolfram-samples.json)
