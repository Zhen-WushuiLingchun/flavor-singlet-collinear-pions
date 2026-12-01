# Exact seven-state scalar examples

These checks cover the single-soft cancellation in Eq. (3.25) and the seven-point contact vertex in Appendix B. With pion 6 soft, Eq. (3.25) has two contact terms and one exchange. The exchange denominator is the nonzero invariant $s_{561}=s_{51}$. Both systems calculate the residual with the five remaining charges left symbolic.

The contact vertex in Eq. (B.3) is linear in each pion momentum and quadratic in the singlet momentum. Both scripts check these homogeneities symbolically. For the recoil witness, seed 13017 fixes the free rational spinors, the singlet's right spinor is proportional to $z$, and momentum conservation determines the right spinors of pions 5 and 6. The resulting exact path gives the nonzero singlet coefficient $1087611668416/25$ at order two. The comparison checks the entire recoil polynomial in both systems. [Generated recoil path](recoil-path.json) · [Replay receipt](replay-receipt.json)

Create a fresh output directory and run from the repository root.

```text
mkdir scalar-examples-run
python -B cas/scalar_examples/make_recoil_path.py scalar-examples-run/recoil-path.json
python -B cas/scalar_examples/check_sympy.py scalar-examples-run/recoil-path.json scalar-examples-run/sympy.json
wolframscript -local -file cas/scalar_examples/check_wolfram.wls scalar-examples-run/recoil-path.json scalar-examples-run/wolfram.json
python -B cas/scalar_examples/compare.py scalar-examples-run/sympy.json scalar-examples-run/wolfram.json
```

The seven-point splitting and direct disk evaluations have their own replay. [Seven-point replay](seven_point/README.md)
