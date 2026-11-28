# Exact scalar calculations

Run from the repository root with Python, SymPy, and a native WolframScript installation. The execution receipt records Python 3.13.5, SymPy 1.14.0, and Wolfram Kernel 15.0.1. Choose a new output directory for each run.

```text
python cas/run_checks.py --out cas-output/replay-001
python cas/run_checks.py --check seed --out cas-output/seed-001
```

The source inventory binds these calculations to the manuscript. The equation table records the equation labels and the row IDs of the earlier concordance that was current when these calculations were made. Use the equation labels to find the corresponding rows in the current concordance. The replay receipt records the paired residual checks and exact sample results. [Source inventory](source-provenance.json) · [Equation table](paper-equations.tsv) · [Replay receipt](replay-receipt.json)

| Check | Manuscript labels | Exact data covered |
|---|---|---|
| `disk_bg` | `eq:open-four-period`, `eq:gd-z-normalization`, `eq:klt-product-residue` and related period equations | Berends–Giele (BG) and Kawai–Lewellen–Tye (KLT) coefficients through weight two at n=4,5 and one denominator-cleared endpoint with individually nonzero poles. |
| `seed` | `eq:five-state-normalization`, `eq:cayley-current-rules`, `eq:seed-row-definitions`, `eq:main` | Seeds for six open-string slots and five mixed states, including the 36 P₂ polynomials read independently from Lean. |
| `phase_soft` | `eq:dr-pfaffian-phase`, `eq:scalar-cut-phase`, `eq:scalar-disk-conversion`, `eq:parent-c-soft` and related equations | Local sign, contour, and adjacent-collapse identities, reduced Pfaffian checks, and two exact collinear tree paths. |
| `gap` | `eq:scalar-same-side-gap-sum`, `eq:gd-cross-sum`, `eq:gd-source`, `eq:gd-half-zero` | Leading kernel, gap, and divider sums at n=8,10 with rank-6 and rank-8 Gram matrices. The half-residue proof uses separate evidence. |
| `dr_action` | `eq:chy-action-conversion`, `eq:scalar-pure-pion-cut-coefficients`, `eq:scalar-cut-phase` | Independent Yang–Mills and Cayley trees at n=4,6,8 and the 4-by-6 physical cut at n=8. The scripts generate the trees directly, without the Cachazo–He–Yuan (CHY) representation. |
| `qtds` | `eq:qtds-block-current`, `eq:qtds-current-dictionary` | The regular three-pion current and six-pion contact/exchange polynomial. |

## Adjacent double-soft samples

`general_soft/` contains the original paired evaluation scripts and the common rational fixture for eight cases at n=6,8. The saved data compare the constant and linear coefficients of the Cayley amplitude with the exceptional-root formula G1 and the general expansion G2 under two consistent choices of hard continuation. The controls record the effect of a wrong sign, a fixed hard factor paired with the unprojected derivative, and omission of the soft-pair inner product. The provenance file binds the same fixture and script bytes to both original outputs and lists the double-soft equation labels. [Recorded provenance](general_soft/recorded/provenance.json)

For a fresh replay, copy `fixture.json`, `verify_sympy.py` and `verify_wolfram.wls` from `general_soft/` into an empty run directory and invoke these commands from that directory. The programs write fresh result files there.

```text
python verify_sympy.py
wolframscript -local -file verify_wolfram.wls
```

## Earlier calculations and their domains

The eight-input period and chiral calculation uses fourteen independent invariants. The earlier SymPy record reconstructs the 120 diagram/row expressions and polynomial division, and the corresponding Wolfram record uses finite sampling for the complete 120-row H₃ check. The nine-external-state QTDS comparison concerns 70 squarefree degree-four source-label coefficients in a different calculation with 28 independent pair invariants. The large input files for both calculations remain in the earlier companion. The commands above replay the calculations packaged here. [Earlier companion](https://github.com/Zhen-WushuiLingchun/collinear-disk-amplitudes)

## Final scalar manuscript

The replay guide gives the command and exact comparisons for the complete manuscript. Its filename retains the `round8` prefix used by the scripts and result files. [CAS replay guide](round8-guide.md)
