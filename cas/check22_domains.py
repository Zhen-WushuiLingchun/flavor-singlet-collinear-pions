"""Revisit check_22 part 4 in exact rational functions and audit its cut domains."""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
from subprocess import run
import sys

import sympy as sp

from fractions import Fraction as F
from capture_frozen import B3S, coefficient, line_data, table, valuation

HERE = Path(__file__).resolve().parent
SOURCE = B3S / "check_22_simple_poles.py"
REFERENCE = SOURCE.with_suffix(".json")
T = sp.Symbol("t")


def regular_single_cut_control():
    """Put the same n=4 selected cut on its smooth open part."""
    from b3s_lib import cayley, line, ym

    n, word, cut, anchors = 4, [1, 2, 3, 4], [1, 2], [1, 4]
    s0 = {(1, 2): F(0), (1, 3): F(-1), (1, 4): F(1),
          (2, 3): F(1), (2, 4): F(-1), (3, 4): F(0)}
    d = {(1, 2): F(1), (1, 3): F(-1), (1, 4): F(0),
         (2, 3): F(0), (2, 4): F(-1), (3, 4): F(1)}
    y = ym(line(s0, d), n, *anchors, word)
    a = cayley(line(s0, d), n, word)
    assert coefficient(y, 0) == coefficient(a, 0) == "1"
    return {"kind": "cut_diff", "line": 170, **line_data(n, word, anchors, s0, d), "cut": cut,
            "other_poles_at_0": [], "expected": {"orders": [valuation(y), valuation(a)],
            "minus_one": [coefficient(y, -1), coefficient(a, -1)], "constant": ["1", "1"]}}


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, value):
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, indent=2)
        out.write("\n")


def frozen_capture(work):
    rows = []
    source_name = str(SOURCE)
    active = {}

    def profiler(frame, event, value):
        if event != "return" or frame.f_code.co_name not in {"ym", "cayley"}:
            return
        caller = frame.f_back
        if caller is None or caller.f_code.co_filename != source_name or caller.f_lineno != 170:
            return
        if frame.f_code.co_name == "ym":
            active["y"] = value
            return
        n, word, cut, x, y, x0, d = (caller.f_locals[key] for key in ("n", "W", "I", "x", "y", "x0", "d"))
        difference = active.pop("y") - (-1)**(n // 2) * value
        precision = getattr(difference, "prec", 10**6)
        through = min(5, precision - 1)
        rows.append({
            "id": len(rows) + 1, "frozen_source_line": 170, "cut": list(cut),
            **line_data(n, word, [cut[0], n], x0, d),
            "drawn_x": table(x, n), "drawn_y": table(y, n),
            "frozen_series_precision_exclusive": precision if precision != 10**6 else None,
            "frozen_diff_powers": list(range(-1, through + 1)),
            "frozen_diff_coefficients": [coefficient(difference, p) for p in range(-1, through + 1)],
        })

    sys.path.insert(0, str(B3S))
    old = Path.cwd()
    os.chdir(work)
    try:
        with (work / "frozen-python.stdout").open("x", encoding="utf-8") as stdout, redirect_stdout(stdout):
            sys.setprofile(profiler)
            try:
                runpy.run_path(source_name, run_name="__main__")
            except SystemExit as result:
                if result.code:
                    raise RuntimeError(f"Frozen script exit {result.code}") from result
            finally:
                sys.setprofile(None)
        assert read(work / REFERENCE.name) == read(REFERENCE)
        assert len(rows) == read(REFERENCE)["difference_numerator_zero_on_hyperplanes"] == 11
        extra = regular_single_cut_control()
    finally:
        os.chdir(old)
        sys.path.remove(str(B3S))
    rows.append({"id": "single-cut-control", **{key: extra[key] for key in (
        "word", "anchors", "momenta", "twiceGram0", "twiceGram1", "cut")}})
    return rows


def parse_matrix(matrix):
    return sp.Matrix([[sp.Rational(x) for x in row] for row in matrix])


def canonical_fraction(value):
    numerator, denominator = sp.fraction(sp.cancel(value))
    numer = sp.Poly(numerator, T, domain=sp.QQ)
    denom = sp.Poly(denominator, T, domain=sp.QQ)
    leading = denom.LC()

    def coefficient_list(poly):
        if poly.is_zero:
            return ["0"]
        return [str(poly.nth(i) / leading) for i in range(poly.degree() + 1)]

    return {"numerator": coefficient_list(numer), "denominator": coefficient_list(denom)}


def exact_values(row):
    from b3_lib import ANCHOR, Cayley, YM, copy, dot, dr_metric, phys

    g0, g1 = (parse_matrix(row[key]) / 2 for key in ("twiceGram0", "twiceGram1"))
    G = g0 + T * g1
    word = row["word"]
    n = len(word)
    k = {int(r): {i: sp.Rational(x) for i, x in enumerate(v)} for r, v in row["momenta"].items()}

    def g(i, j):
        return G[i, j]

    def divide(x, y):
        y = sp.cancel(y)
        return sp.S.Zero if y == 0 else sp.cancel(x / y)

    class SymbolicYM(YM):
        def current(self, w):
            key = tuple(w)
            if key not in self._cur:
                if len(key) == 1:
                    self._cur[key] = self.e[key[0]]
                else:
                    mom = self.mom(key)
                    denominator = dot(self.G, mom, mom)
                    self._cur[key] = {component: divide(value, denominator)
                                      for component, value in self.numer(key).items()}
            return self._cur[key]

    class SymbolicCayley(Cayley):
        def curr(self, w):
            key = tuple(w)
            if key not in self._cur:
                self._cur[key] = sp.S.One if len(key) == 1 else divide(-self.numer(key), self.prop(key))
            return self._cur[key]

    anchor_labels = set(row["anchors"])
    polarizations = {r: ANCHOR if r in anchor_labels else copy(k[r]) for r in word}
    y = sp.cancel(SymbolicYM(dr_metric(g), {r: phys(k[r]) for r in word}, polarizations).amp(word))
    a = sp.cancel(SymbolicCayley(g, k).amplitude(word))
    diff = sp.cancel(y - (-1)**(n // 2) * a)
    coefficients = sp.series(diff, T, 0, 6).removeO()
    bc = [str(coefficients.coeff(T, power)) for power in range(-1, 6)]
    planar = [word[start:start + length] for length in range(2, n - 1) for start in range(n - length)]
    kv = {r: sp.Matrix([v[i] for i in range(G.rows)]) for r, v in k.items()}

    def channel(block, matrix):
        q = sum((kv[r] for r in block), sp.zeros(G.rows, 1))
        return sp.expand((q.T * matrix * q)[0])

    endpoint = [str(channel(block, g0)) for block in planar]
    transverse = str(channel(row["cut"], g1))
    record = {
        "id": row["id"], "n": n, "cut": row["cut"], "channels": planar,
        "endpoint_channels": endpoint, "selected_slope": transverse,
        "zero_endpoint": g0.is_zero_matrix,
        "coefficient_powers": list(range(-1, 6)), "difference_coefficients": bc,
        "difference": canonical_fraction(diff),
        "cleared_difference": canonical_fraction(sp.prod(channel(block, G) for block in planar) * diff),
        "tree_values": [canonical_fraction(y), canonical_fraction(a)],
    }
    if "drawn_x" in row:
        x, r = (parse_matrix(row[key]) / 2 for key in ("drawn_x", "drawn_y"))
        cx, cy = (channel(row["cut"], G_i) for G_i in (x, r))
        ratio = cx / cy
        record["projection"] = {
            "selected_c_x": str(cx), "selected_c_y": str(cy), "ratio": str(ratio),
            "draws_proportional": x == ratio * r, "endpoint_reproduced": g0 == x - ratio * r,
        }
        known = [bc[p + 1] for p in row["frozen_diff_powers"]]
        assert known == row["frozen_diff_coefficients"], (row["id"], known)
    else:
        record["endpoint_tree_values"] = [str(value.subs(T, 0)) for value in (y, a)]
    return record


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    args = cli.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    frozen_hashes = {path.name: digest(path) for path in (SOURCE, REFERENCE, B3S / "b3_lib.py", B3S / "b3s_lib.py")}
    rows = frozen_capture(work)
    write(work / "inputs.json", rows)
    sys.path.insert(0, str(B3S))
    try:
        python = [exact_values(row) for row in rows]
    finally:
        sys.path.remove(str(B3S))
    write(work / "sympy-results.json", python)
    wl = HERE / "wolfram/check22-domains.wls"
    tree_driver = HERE / "wolfram/appendix-a.wls"
    sketch = tree_driver.read_text(encoding="utf-8")
    core = sketch.split('inputs = Import["inputs.json", "RawJSON"];')[0]
    assert len(core) < len(sketch) and "ymTree[" in core
    (work / "appendix-a-core.wls").write_text(core, encoding="utf-8")
    shutil.copyfile(wl, work / wl.name)
    command = ["wolframscript", "-file", wl.name]
    with (work / "wolfram.stdout").open("xb") as stdout, (work / "wolfram.stderr").open("xb") as stderr:
        process = run(command, cwd=work, stdout=stdout, stderr=stderr)
    process.check_returncode()
    actual = read(work / "wolfram-results.json")
    for expected, computed in zip(python, actual["rows"], strict=True):
        assert computed == expected, (expected, computed)
    assert frozen_hashes == {path.name: digest(path) for path in (SOURCE, REFERENCE, B3S / "b3_lib.py", B3S / "b3s_lib.py")}
    original = python[:-1]
    singular, = (r for r in original if r["zero_endpoint"])
    assert singular["n"] == 4 and singular["cut"] == [1, 2] and singular["endpoint_channels"] == ["0", "0"]
    assert singular["projection"]["draws_proportional"] and singular["projection"]["endpoint_reproduced"]
    assert python[-1]["endpoint_channels"] == ["0", "1"] and python[-1]["endpoint_tree_values"] == ["1", "1"]
    assert all(row["difference"]["numerator"] == ["0"] and row["cleared_difference"]["numerator"] == ["0"]
               for row in python)
    assert all(r["projection"]["endpoint_reproduced"] for r in original)
    receipt = {
        "status": "CROSS_CAS_CHECKED",
        "paper_sha256": "3fb28e722b585e4efca6004e13536caa432a42f419f922cf2e526c1e125e05cc",
        "paper_lines": [1990, 1991, 1992],
        "frozen_source_lines": [164, 170, 175],
        "frozen_hashes": frozen_hashes,
        "python": sys.version,
        "sympy": sp.__version__,
        "wolfram": actual["version"],
        "command": command,
        "exit_code": process.returncode,
        "inputs_sha256": digest(work / "inputs.json"),
        "sympy_results_sha256": digest(work / "sympy-results.json"),
        "wolfram_results_sha256": digest(work / "wolfram-results.json"),
        "driver_sha256": digest(wl),
        "appendix_a_core_sha256": digest(work / "appendix-a-core.wls"),
        "original_rows": len(original), "new_single_cut_samples": 1,
        "frozen_laurent_orders": [
            {k: row[k] for k in ("id", "frozen_series_precision_exclusive",
                                  "frozen_diff_powers", "frozen_diff_coefficients")}
            for row in rows if "frozen_source_line" in row
        ],
        "cases": python,
    }
    write(work / "comparison.json", receipt)
    print(json.dumps({
        "frozen_histogram_exclusive_precision": [r["frozen_series_precision_exclusive"]
                                                  for r in receipt["frozen_laurent_orders"]],
        "zero_endpoint": singular["projection"],
        "new_single_cut": python[-1],
    }, indent=2))


if __name__ == "__main__":
    main()

