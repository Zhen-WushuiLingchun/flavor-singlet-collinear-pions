"""Read-only extraction of the exact inputs used by the frozen Python checks.

Frozen scripts keep their original filenames and RNG, and write JSON only into the
caller's owned run directory. The profiler observes completed calculation values;
it does not substitute results or change any physical recursion.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import runpy
import sys
from fractions import Fraction
from itertools import permutations

BASE = Path(__file__).resolve().parent
B3 = BASE / "frozen/batch3"
B3S = BASE / "frozen/batch3-supplement"
FROZEN = [
    B3 / name for name in (
        "check_10_parity_phase_divisor.py", "check_11_planar_trees.py",
        "check_14_witnesses.py", "check_15_planar_library.py",
    )
] + [
    B3S / name for name in (
        "check_20_scaling.py", "check_21_soft_path.py", "check_22_simple_poles.py",
        "check_26_witnesses.py",
    )
]
F = Fraction


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def number(value):
    return str(F(value or 0))


def normalized(value):
    if isinstance(value, F):
        return number(value)
    if isinstance(value, dict):
        return {key: normalized(inner) for key, inner in value.items()}
    if isinstance(value, (list, tuple)):
        return [normalized(inner) for inner in value]
    return value


def table(s, n):
    return [[number(s.get(tuple(sorted((i, j))), 0)) for j in range(1, n)]
            for i in range(1, n)]


def chart(n):
    return {str(i): [int(i == j) if i < n else -1 for j in range(1, n)] for i in range(1, n + 1)}


def tree_data(metric, k, word, anchors=None, pol=None):
    basis = sorted({a for r in word for a in k[r]})
    record = {
        "word": list(word),
        "metric": [[number(metric(a, b)) for b in basis] for a in basis],
        "momenta": {str(r): [number(k[r].get(a)) for a in basis] for r in set(word)},
    }
    if anchors is not None:
        record["anchors"] = anchors
    if pol:
        d = len(basis)
        offset = {("p", a): i for i, a in enumerate(basis)}
        offset.update({("c", a): i + d for i, a in enumerate(basis)})
        offset[("v",)] = 2 * d
        record["polarization"] = {}
        for r, override in pol.items():
            vector = ["0"] * (2 * d + 1)
            for index, coeff in override.items():
                vector[offset[index]] = number(coeff)
            record["polarization"][str(r)] = vector
    return record


def valuation(value):
    if hasattr(value, "val"):
        return value.val()
    return 0 if value else None


def coefficient(value, exponent):
    if hasattr(value, "coeff"):
        return number(value.coeff(exponent))
    return number(value if exponent == 0 else 0)


def line_data(n, word, anchors, s0, d):
    return {"word": list(word), "anchors": anchors, "momenta": chart(n),
            "twiceGram0": table(s0, n), "twiceGram1": table(d, n)}


def interpolate(points):
    """Return exact monomial coefficients from the frozen evaluations."""
    xs = [x for x, _ in points]
    dd = [v for _, v in points]
    for j in range(1, len(dd)):
        for k in reversed(range(j, len(dd))):
            dd[k] = (dd[k] - dd[k - 1]) / (xs[k] - xs[k - j])
    polynomial = [dd[-1]]
    for k in reversed(range(len(dd) - 1)):
        shifted = [F(0), *polynomial]
        for j, c in enumerate(polynomial):
            shifted[j] -= xs[k] * c
        shifted[0] += dd[k]
        polynomial = shifted
    return [number(x) for x in polynomial]


def run_frozen(source, output):
    check_id = source.name[6:8]
    rows = output.setdefault(check_id, [])
    series = {}
    final_record = {}
    source_name = str(source)

    def save(frame, kind, row, value):
        row.update({"line": frame.f_lineno, "kind": kind, "expected": value})
        rows.append(row)

    def profile(frame, event, value):
        if event != "return":
            return
        caller = frame.f_back
        if caller is None:
            return
        fun = frame.f_code.co_name
        if fun not in {"projected_tree", "amplitude", "ym", "cayley", "<module>", "run_case", "poly_test"}:
            return
        filename = Path(frame.f_code.co_filename).name
        locals_ = frame.f_locals
        if caller.f_code.co_filename == source_name:
            if filename == "b3_lib.py" and fun == "projected_tree":
                if check_id not in {"10", "14", "20"} or (check_id == "14" and caller.f_lineno < 200):
                    return
                g, k, i, j, word = (locals_[x] for x in ("g", "k", "i", "j", "W"))
                save(caller, "YM", tree_data(g, k, word, [i, j], locals_["pol"]), number(value[0]))
            elif filename == "b3_lib.py" and fun == "amplitude":
                if check_id not in {"10", "11", "14", "15", "20"} or (check_id == "14" and caller.f_lineno < 200):
                    return
                obj, word = locals_["self"], locals_["W"]
                row = tree_data(obj.g, obj.k, word)
                if check_id in {"11", "15"}:
                    row["expand"] = True
                save(caller, "Cayley", row, number(value))
            elif filename == "b3s_lib.py" and fun in {"ym", "cayley"}:
                if check_id == "20":
                    n, word, s = (locals_[x] for x in ("n", "W", "table"))
                    row = {"word": list(word), "momenta": chart(n), "twiceGram0": table(s, n)}
                    if fun == "ym":
                        row["anchors"] = [locals_["i"], locals_["j"]]
                    save(caller, "YM" if fun == "ym" else "Cayley", row, number(value))
                elif check_id == "22" and caller.f_lineno in {124, 170}:
                    state = caller.f_locals
                    n, word, cut, s0, d = (state[x] for x in ("n", "W", "I", "x0", "d"))
                    if fun == "ym":
                        series["last_y"] = value
                    else:
                        y, a = series.pop("last_y"), value
                        row = line_data(n, word, [cut[0], n], s0, d)
                        row["cut"] = list(cut)
                        row["other_poles_at_0"] = [
                            X for X in state["blocks"](n) if X != cut and state["channel"](s0, X) == 0
                        ]
                        expected = {"orders": [valuation(y), valuation(a)],
                                    "minus_one": [coefficient(y, -1), coefficient(a, -1)]}
                        save(caller, "cut_order" if caller.f_lineno == 124 else "cut_diff", row, expected)
        elif frame.f_code.co_filename == source_name and fun == "<module>":
            if "out" in locals_:
                final_record.update(locals_["out"])
        if frame.f_code.co_filename != source_name:
            return
        if check_id == "21" and fun == "run_case":
            n, word, i, j, ell, s0, d, y, a = (locals_[x] for x in ("n", "W", "i", "j", "l", "s0", "d", "Y", "A"))
            row = line_data(n, word, [i, j], s0, d)
            row["soft_leg"] = ell
            save(frame, "soft", row, {"orders": [valuation(y), valuation(a)],
                                      "first": [coefficient(y, 1), coefficient(a, 1)]})
        elif check_id == "22" and fun == "poly_test":
            n, fn, drop, x, d, vals, deg = (locals_[x] for x in ("n", "f", "drop", "x", "d", "vals", "deg"))
            is_ym = "ym" in fn.__code__.co_names
            scope = fn.__globals__
            word = scope["W"]
            anchors = ([1, 4] if drop else [scope["i"], scope["j"]]) if is_ym else []
            row = line_data(n, word, anchors, x, d)
            row.update({"tree": "YM" if is_ym else "Cayley", "omit": drop or [],
                        "samples": [number(t) for t, _ in vals], "degree_bound": deg})
            expected = {"samples": [number(v) for _, v in vals]}
            if drop is None:
                expected["coefficients"] = interpolate(vals[:deg + 1])
            save(frame, "polynomial", row, expected)

    module_names = {"b3_lib", "b3s_lib"}
    for module in module_names:
        sys.modules.pop(module, None)
    sys.path.insert(0, str(source.parent))
    sys.setprofile(profile)
    try:
        runpy.run_path(str(source), run_name="__main__")
    except SystemExit as result:
        if result.code:
            raise RuntimeError(f"{source.name} exit code {result.code}") from result
    finally:
        sys.setprofile(None)
        sys.path.remove(str(source.parent))
    if check_id == "26":
        w = final_record["W4"]
        def as_table(entries):
            return {tuple(int(x) for x in k): F(v) for k, v in entries.items()}
        row = line_data(6, range(1, 7), [1, 5], as_table(w["s0"]), as_table(w["d"]))
        row["soft_leg"] = 3
        rows.append({"kind": "soft", "line": 52, **row, "expected": {
            "orders": [w["order_Y"], w["order_A"]], "first": [w["Y1"], w["A1"]]}})
        base = {(1, 2): F(3), (2, 3): F(2), (1, 3): F(-5)}
        for pair in permutations(range(1, 5), 2):
            rows.append({"kind": "YM", "line": 26, "word": list(range(1, 5)),
                         "momenta": chart(4), "anchors": pair, "twiceGram0": table(base, 4),
                         "expected": w3_single(final_record)})
        rows.append({"kind": "Cayley", "line": 27, "word": list(range(1, 5)),
                     "momenta": chart(4), "twiceGram0": table(base, 4),
                     "expected": final_record["W3"]["cayley"]})
        scaled = table({pair: value * 3 for pair, value in base.items()}, 4)
        for kind, key in (("YM", "scaled_by_3"), ("Cayley", "cayley_scaled_by_3")):
            rows.append({"kind": kind, "line": 29, "word": list(range(1, 5)),
                         "momenta": chart(4), "anchors": [1, 3], "twiceGram0": scaled,
                         "expected": final_record["W3"][key]})
    if check_id == "14":
        site = final_record["W1_cut_point"]
        s = {tuple(int(x) for x in key[1:]): F(val) for key, val in site["s0"].items()}
        d = {(2, 3): F(1), (1, 5): F(-1)}
        row = line_data(site["n"], site["W"], [site["i"], site["j"]], s, d)
        rows.append({"kind": "witness_cut", "line": 73, **row, "cut": site["I"],
                     "expected": [site["value_ym"], site["value_nlsm"]]})
    return final_record


def w3_single(record):
    value, = record["W3"]["values"]
    return value


def main():
    run = Path(sys.argv[1]).resolve()
    run.mkdir(parents=True, exist_ok=False)
    frozen_sources = {*FROZEN, B3 / "b3_lib.py", B3S / "b3_lib.py", B3S / "b3s_lib.py"}
    frozen_json = [source.with_suffix(".json") for source in FROZEN]
    hashes = {str(path.relative_to(BASE)): sha(path) for path in sorted(frozen_sources | set(frozen_json))}
    rows = {}
    old = Path.cwd()
    os.chdir(run)
    try:
        for source in FROZEN:
            run_frozen(source, rows)
            observed = json.loads(Path(source.with_suffix(".json").name).read_text())
            pinned = json.loads(source.with_suffix(".json").read_text())
            if observed != pinned:
                raise RuntimeError(f"Frozen output differs from original: {source.name}")
    finally:
        os.chdir(old)
    assert hashes == {name: sha(BASE / name) for name in hashes}
    (run / "inputs.json").write_text(json.dumps(normalized(rows), indent=1), encoding="utf-8")
    (run / "capture.json").write_text(json.dumps({
        "command": ["python", "-B", "-X", "utf8", "capture_frozen.py", run.name],
        "python": sys.version, "sympy": __import__("sympy").__version__,
        "unchanged_frozen_sha256": hashes, "rows": {key: len(val) for key, val in rows.items()},
    }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()

