# Seven-point splitting and disk checks

## Symbolic splitting

The scripts compare Eq. (3.24) with the reduced expression (5.13) and with both releases in Eqs. (5.15)–(5.16). They use fifteen independent hard pair invariants and $t_i=-\sum_{j\ne i}s_{ij}$, so the total parent virtuality can vary. The reduced expression has thirteen free coordinates. Each of the four single-invariant releases and two single-charge releases has ten. SymPy eliminates the slice equations by row reduction, and Wolfram solves them directly. Both evaluate the six cyclic exchange and contact contributions and require that none of the channel denominators vanish identically on the chosen slice. Each residual is the zero rational function.

## Five disk values

The input generator rebuilds the 120 cubic weights and Cayley diagram lists in the same fixed hard ordering as the symbolic disk calculation. It also builds five exact affine paths by solving the linear constraints on each zero locus or release and choosing the free coordinates and directions with one fixed seed per path. In each case the split legs carry $P/2$, with $P^2=0$. The affine direction lies in the same fourteen-coordinate on-shell chart. Sections 5.1–5.2 specify the zero loci and the two types of release.

SymPy computes the Laurent coefficients from the graph expansion and independently evaluates the source formula at the five endpoints. Wolfram constructs the Cayley columns by the ordered current recursion with the shared cubic weights. The calculations agree on the constant term, the coefficients of $z^{-2}$ and $z^{-1}$, and the number of contributing columns. These values refer to the five specified paths.

| Kinematics | Constant term | Coefficients of $z^{-2},z^{-1}$ | Nonzero column constants |
| --- | ---: | --- | ---: |
| Skinny zero | 0 | (0, 0) | 48 |
| Bulk zero | 0 | (0, 0) | 44 |
| Two-pion rectangle | 0 | (0, 0) | 31 |
| Release of $s_{14}$ | $-15536709760/84309$ | (0, 0) | 53 |
| Release of $t_1$ | $723713375/362$ | (0, 0) | 31 |

## Replay

Run from the repository root with Python, SymPy, and native WolframScript. Use a fresh output directory.

```text
mkdir seven-point-run
python -B cas/scalar14/build_inputs.py --out seven-point-run/period-inputs
python -B cas/scalar_examples/seven_point/prepare.py seven-point-run/period-inputs seven-point-run/disk-inputs.json
python -B cas/scalar_examples/seven_point/disk_sympy.py seven-point-run/disk-inputs.json seven-point-run/disk-sympy.json
wolframscript -local -file cas/scalar_examples/seven_point/disk_wolfram.wls seven-point-run/disk-inputs.json seven-point-run/disk-wolfram.json
python -B cas/scalar_examples/seven_point/splitting_sympy.py seven-point-run/splitting-sympy.json
wolframscript -local -file cas/scalar_examples/seven_point/splitting_wolfram.wls seven-point-run/splitting-wolfram.json
python -B cas/scalar_examples/seven_point/compare.py seven-point-run
```

See the disk generator and the recorded native values for the detailed inputs, commands, and versions. [Disk generator](../../scalar14/README.md) · [Replay receipt](replay-receipt.json)
