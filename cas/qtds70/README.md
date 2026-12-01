# Nine-state QTDS check

The calculation compares the Cayley and Dyson–Maleev finite-vertex trees in one fixed cyclic flavor ordering of eight massless pions with one singlet source insertion. It tests the eight-pion instance of Eq. (4.9) (`eq:qtds-alln`) for both global alternating assignments. The source momentum is \(P=-\sum_i k_i\), with arbitrary \(P^2\). The generic kinematic field treats all 28 pair invariants \(s_{ij}=2 k_i\cdot k_j\) as independent. The domain excludes \(K_W^2=0\) for each cyclic contiguous word \(W\) of length three or five. The [paper binding](../../docs/paper-binding.json) identifies the manuscript version.

## Reproduce the data

From the repository root, install the pinned Python dependencies and run both engines with an unused output directory. The script expects a local Wolfram kernel accessible through `wolframscript`. Pass `--wolfram` to select its executable.

```sh
python -m pip install -r cas/qtds70/requirements.txt
python -B cas/qtds70/replay.py --out work/qtds70
```

The four phases write separate exact results and logs. The receipt records the input and output hashes, software versions, commands, exit codes and times. Add `--resume` with the same output directory to reuse completed phases whose source and output hashes verify. An unfinished phase gets a fresh attempt directory and runs without a time limit.

Standard Python can check the supplied [outputs](recorded/) and [receipt](verification.json).

```sh
python -B cas/qtds70/replay.py --verify-recorded
```

## Mathematical inputs and comparison

The Python and Wolfram entry points generate all inputs from the formulas below. Each engine constructs the two sets of currents and source terms separately.

| Input | Definition and generation |
|---|---|
| Ordered word and kinematics | The labels are `1` through `8`. Each engine enumerates the 28 unordered hard pairs. For a word \(W\), \(K_W^2=\sum_{i,j\in W,\ i<j}s_{ij}\). The pion momenta are outgoing, so \(P^2=\sum_{i<j}s_{ij}\) and \(t_i=2P\cdot k_i=-\sum_{j\ne i}s_{ij}\). |
| Pion currents | The Cayley kinetic term and the finite interaction in Eq. (4.3) (`eq:qtds-action`) give the two ordered recurrences with propagator \(-1/K_W^2\). A singleton current is 1. The scripts enumerate odd ordered splits of each current word and verify Eq. (4.8) (`eq:qtds-current-dictionary`) for the 16 words that occur. [SymPy recursions](qtds_core/gen_part3.py), [Wolfram recursions](checks_wolfram.wls) |
| Single-source trees | The scripts cut the cyclic word into 29 partitions of four, six or eight odd blocks. Each block carries the sum of its source tags. The Cayley weighting uses the odd gaps of Eq. (3.23) (`eq:odd-gap-vertex`), and the finite weighting uses \(W_4,W_6,W_8\) from Eq. (4.5) (`eq:qtds-vertices`). In particular, \(W_4=t_1t_2t_3t_4/12\). [SymPy tree assembly](qtds_core/gen_part4.py), [SymPy coefficient extraction](checks_sympy.py), [Wolfram tree assembly and extraction](checks_wolfram.wls) |
| Bivariate specialization | Both scripts generate \(s_{ij}=(19i+7j)u+(11i-13j)v+ij+i+j\) for \(i<j\), substitute the physical charges and assemble the trees for the assignment beginning with \(X\). This gives \(P^2=2772u-1260v+798\) on the map. |

The full-field phase treats the eight tags as formally independent before their physical substitution. It expresses both Cayley and finite source coefficients as polynomials in formal Cayley current symbols after checking the current dictionary over the 28 invariants. In the exact outputs, a key such as `1234` denotes the coefficient of \(t_1t_2t_3t_4\). Its polynomial terms list the current-word labels and a rational coefficient. The empty word-label list denotes a constant. For each alternating assignment the two CAS agree on all 70 squarefree degree-four tag coefficients and give zero for all 16 current residuals.

The bivariate phase also compares a nonzero fully normalized amplitude. It records exact rows `[[power_u, power_v], coefficient]` for its numerator and denominator, and compares all 231 numerator terms and 153 denominator terms directly. The manuscript gives the separate all-multiplicity argument.
