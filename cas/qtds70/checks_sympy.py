"""Regenerate the nine-state source coefficients in SymPy."""

from __future__ import annotations

import argparse
from itertools import combinations, product
import json
import os
from pathlib import Path
import sys
from time import perf_counter

os.environ.setdefault("SYMPY_GROUND_TYPES", "flint")
import flint
import sympy as sp
from sympy.polys.domains import QQ

sys.path.insert(0, str(Path(__file__).resolve().parent / "qtds_core"))
from gen_part3 import Cayley, Kin, QTDS
from gen_part4 import blocks_of, cyclic_block_starts, source_amp_cayley, source_amp_qtds


WORD = tuple(range(1, 9))
PAIRS = tuple(combinations(WORD, 2))
TAG_SETS = tuple(combinations(WORD, 4))
MAP = "s_ij=(19i+7j)u+(11i-13j)v+ij+i+j, 1<=i<j<=n"
NORMALIZATION = {
    "pair": "s_ij=2*k_i.k_j",
    "source_momentum": "P=-sum_i k_i",
    "physical_tag": "t_i=-sum_(j!=i) s_ij",
    "propagator": "-1/K_w^2",
    "W4": "t1*t2*t3*t4/12",
}


class FreeKin(Kin):
    def __init__(self):
        self.s = {(i, j): sp.Symbol(f"s{i}_{j}") for i, j in PAIRS}


class MappedKin(Kin):
    def __init__(self):
        self.field = QQ.frac_field("u", "v")
        u, v = self.field.gens
        self.s = {(i, j): (19*i+7*j)*u+(11*i-13*j)*v+i*j+i+j for i, j in PAIRS}
        self.t = {i: -sum(self.sij(i, j) for j in WORD if j != i) for i in WORD}


def word_key(word):
    return "".join(map(str, word))


def cayley_selectors(valence):
    for indices in combinations(range(valence), 4):
        gaps = [b-a for a, b in zip(indices, indices[1:])]
        gaps.append(indices[0]+valence-indices[-1])
        if all(gap % 2 == 1 for gap in gaps):
            yield indices, (-1)**(valence//2-2) * sp.Rational(1, 12)


def qtds_selectors(blocks, polarity):
    valence = len(blocks)
    if valence == 4:
        yield tuple(range(4)), sp.Rational(1, 12)
        return
    positive = tuple(i for i, block in enumerate(blocks) if polarity[block[0]] == 1)
    negative = tuple(i for i, block in enumerate(blocks) if polarity[block[0]] == -1)
    if len(positive) != valence//2 or len(negative) != valence//2:
        raise ValueError(f"Source block polarities are inconsistent for {blocks}")
    if valence == 6:
        for i in negative:
            yield (*positive, i), sp.Rational(1, 12)
    elif valence == 8:
        yield positive, sp.Rational(1, 6)
    else:
        raise ValueError(f"Unexpected source valence {valence}")


def accumulate(table, blocks, selectors, current_product):
    for indices, weight in selectors:
        for choices in product(*(blocks[k] for k in indices)):
            table[tuple(sorted(choices))] += weight * current_product


def polynomial_terms(expr, formal_currents):
    polynomial = sp.Poly(expr, *formal_currents.values(), domain=sp.QQ)
    rows = []
    for powers, coefficient in polynomial.terms():
        if coefficient:
            words = [word_key(word) for word, power in zip(formal_currents, powers)
                     for _ in range(power)]
            rows.append([words, str(coefficient)])
    return rows


def run_field():
    kin = FreeKin()
    cayley = Cayley(kin)
    partitions = [blocks_of(WORD, starts, gaps) for starts, gaps in cyclic_block_starts(len(WORD))]
    current_words = sorted({block for blocks in partitions for block in blocks if len(block) > 1},
                           key=lambda block: (len(block), block))
    formal_currents = {block: sp.Symbol("c" + word_key(block)) for block in current_words}

    def c(block):
        return formal_currents.get(block, sp.S.One)

    runs = []
    for orientation in (1, -1):
        polarity = {i: orientation * (1 if i % 2 else -1) for i in WORD}
        qtds = QTDS(kin, polarity)
        dictionary = {}
        for block in current_words:
            shift = 0
            if polarity[block[0]] == -1:
                if len(block) == 3:
                    shift = -1
                elif len(block) == 5:
                    shift = 1-sum(c(block[i:i+3]) for i in range(3))
                else:
                    raise ValueError(f"Unexpected current word {block}")
            dictionary[block] = c(block) + shift
        actual_currents = {sym: cayley.J(block) for block, sym in formal_currents.items()}
        current_residuals = {}
        for block in current_words:
            residual = sp.cancel(qtds.J(block)-dictionary[block].xreplace(actual_currents))
            if residual != 0:
                raise ValueError(f"Orientation {orientation}, current {block}: {residual}")
            current_residuals[word_key(block)] = str(residual)

        c_table = dict.fromkeys(TAG_SETS, sp.S.Zero)
        q_table = dict.fromkeys(TAG_SETS, sp.S.Zero)
        for blocks in partitions:
            accumulate(c_table, blocks, cayley_selectors(len(blocks)), sp.prod(c(b) for b in blocks))
            accumulate(q_table, blocks, qtds_selectors(blocks, polarity),
                       sp.prod(dictionary.get(b, sp.S.One) for b in blocks))
        source_residuals = {}
        coefficients = {}
        for subset in TAG_SETS:
            key = word_key(subset)
            left = polynomial_terms(c_table[subset], formal_currents)
            right = polynomial_terms(q_table[subset], formal_currents)
            residual = sp.expand(c_table[subset]-q_table[subset])
            if residual != 0 or left != right:
                raise ValueError(f"Orientation {orientation}, tag {key}: {residual}; {left} vs {right}")
            source_residuals[key] = str(residual)
            coefficients[key] = {"cayley": left, "qtds": right}
        runs.append({"orientation": orientation, "cyclic_source_partitions": len(partitions),
                     "current_residuals": current_residuals,
                     "source_t_subset_residuals": source_residuals, "coefficients": coefficients})
    return {"free_sij": len(PAIRS), "source_mass_constraint": "none",
            "excluded_loci": ["K_" + word_key(block) + "^2" for block in current_words],
            "formal_currents": [word_key(block) for block in current_words], "runs": runs}


def rational_rows(expr):
    def rows(poly):
        return [[list(powers), str(value)] for powers, value in sorted(poly.to_dict().items(), reverse=True)]
    return {"numerator": rows(expr.numer), "denominator": rows(expr.denom)}


def run_mapped():
    kin = MappedKin()
    polarity = {i: 1 if i % 2 else -1 for i in WORD}
    cayley = source_amp_cayley(kin, WORD)
    qtds = source_amp_qtds(kin, WORD, polarity)
    if cayley != qtds:
        raise ValueError(f"Mapped residual: {cayley-qtds}")
    return {"map": MAP, "variables": ["u", "v"], "orientation": 1,
            "P_squared": rational_rows(sum(kin.s.values())),
            "mapped_residual": str(cayley-qtds), "amplitude_canonical": rational_rows(cayley),
            "amplitude_qtds_canonical": rational_rows(qtds)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("field", "mapped"))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    started = perf_counter()
    if args.output.exists():
        raise FileExistsError(args.output)
    result = (run_field if args.mode == "field" else run_mapped)()
    result.update({"mode": args.mode, "pions": len(WORD), "normalization": NORMALIZATION,
                   "software": {"python": sys.version.split()[0], "sympy": sp.__version__,
                                "python_flint": flint.__version__,
                                "ground_types": sp.external.gmpy.GROUND_TYPES},
                   "elapsed_seconds": perf_counter()-started})
    temporary = args.output.with_suffix(".tmp")
    temporary.write_bytes((json.dumps(result, indent=2) + "\n").encode("utf-8"))
    temporary.replace(args.output)


if __name__ == "__main__":
    main()
