"""Generate eight-input weight-two periods and five exact Gram fixtures."""

from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime, timezone
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import prod
from pathlib import Path
from random import Random
import sys
from time import perf_counter

import sympy as sp

from generators import mandelstam_ring


FINITE = tuple(range(1, 8))
PAIR = tuple(p for p in combinations(FINITE, 2) if p != (1, 7))
ORDERS = tuple(permutations(range(2, 7)))
KERNEL_FACTORS = tuple(
    tuple(
        tuple((tuple(sorted((1, a))),) + tuple(tuple(sorted((b, a))) for b in gamma[:k]
                                                     if delta.index(b) < delta.index(a))
              for k, a in enumerate(gamma))
        for gamma in ORDERS)
    for delta in ORDERS
)


def add_into(target, source, scale=1):
    for word, value in source.items():
        target[word] += scale * value


def commutator(left, right):
    out = defaultdict(int)
    for a, x in left.items():
        for b, y in right.items():
            product = x * y
            out[a + b] += product
            out[b + a] -= product
    return {word: value for word, value in out.items() if value}


@lru_cache(None)
def cuts(word, count):
    ends = tuple(combinations(range(1, len(word)), count - 1))
    return tuple(tuple(word[i:j] for i, j in zip((0,) + c, c + (len(word),))) for c in ends)


def period_row(point):
    gram = dict(zip(PAIR, point))
    gram[1, 7] = -sum(point)

    def mass(word):
        return sum(gram[p] for p in combinations(word, 2))

    def dot(a, b):
        return sum(gram[i, j] for i in a for j in b)

    @lru_cache(None)
    def current(word):
        if len(word) == 1:
            return {word: 1}, {}
        denominator = mass(word)
        if not denominator:
            raise ValueError(f"Singular period interpolation pole at {word}")
        return tuple({w: value / denominator for w, value in layer.items() if value}
                     for layer in numerator(word))

    def numerator(word):
        z0, z2 = defaultdict(Fraction), defaultdict(Fraction)
        for a, b in cuts(word, 2):
            a0, a2 = current(a)
            b0, b2 = current(b)
            add_into(z0, commutator(a0, b0))
            add_into(z2, commutator(a0, b2))
            add_into(z2, commutator(a2, b0))
        for a, b, c in cuts(word, 3):
            x, y, z = (current(w)[0] for w in (a, b, c))
            add_into(z2, commutator(x, commutator(z, y)), dot(a, b))
            add_into(z2, commutator(commutator(y, x), z), dot(b, c))
        for a, b, c, d in cuts(word, 4):
            w, x, y, z = (current(p)[0] for p in (a, b, c, d))
            add_into(z2, commutator(commutator(w, x), commutator(z, y)))
            add_into(z2, commutator(commutator(w, y), commutator(x, z)))
        return z0, z2

    leading, quadratic = numerator(FINITE)
    dual_basis = [(7, 1) + gamma for gamma in ORDERS]
    z0 = [leading.get(word, 0) for word in dual_basis]
    z2 = [quadratic.get(word, 0) for word in dual_basis]
    # Use the directed product for the inverse leading period. Calibrate the
    # basis and its overall sign at every point using the leading row.
    constant, result = [], []
    factor_values = {}
    for column in KERNEL_FACTORS:
        klt = []
        for factors in column:
            value = 1
            for factor in factors:
                if factor not in factor_values:
                    factor_values[factor] = sum(gram[p] for p in factor)
                value *= factor_values[factor]
            klt.append(-value)
        constant.append(sum(z * k for z, k in zip(z0, klt)))
        result.append(sum(z * k for z, k in zip(z2, klt)))
    if constant != [1] + [0] * (len(ORDERS) - 1):
        raise ValueError("The ordered leading period does not invert the directed kernel")
    return result


def points():
    zero = (0,) * len(PAIR)
    basis = [tuple(int(j == i) for j in range(len(PAIR))) for i in range(len(PAIR))]
    return [zero, *basis, *[tuple(2 * x for x in e) for e in basis],
            *[tuple(x + y for x, y in zip(basis[i], basis[j]))
              for i, j in combinations(range(len(PAIR)), 2)]]


def variation_values(out, resume):
    path = out / "period-nodes.json"
    source = sha256(Path(__file__).read_bytes()).hexdigest()
    nodes = points()
    data = {}
    if resume and path.exists():
        checkpoint = json.loads(path.read_text(encoding="utf-8"))
        data = checkpoint["values"]
        if (checkpoint["script_sha256"] != source
                or checkpoint["python"] != sys.version.split()[0]
                or checkpoint["values_sha256"] != sha256(encode_json(data)).hexdigest()
                or list(data) != [str(i) for i in range(len(data))]):
            raise ValueError("Inconsistent period-node checkpoint")
        if len(data) > len(nodes) or any(len(row) != 120 for row in data.values()):
            raise ValueError("Invalid period-node checkpoint shape")

    for i in range(len(data), len(nodes)):
        row = period_row(tuple(1 + a for a in nodes[i]))
        data[str(i)] = [str(value) for value in row]
        if (i + 1) % 12 == 0 or i + 1 == len(nodes):
            save(path, encode_json({"script_sha256": source, "python": sys.version.split()[0],
                                    "values_sha256": sha256(encode_json(data)).hexdigest(),
                                    "values": data}))
            print(f"{i + 1}/{len(nodes)} exact period nodes", flush=True)
    return [[Fraction(x) for x in row] for row in data.values()]


def recover_period_polynomials(values):
    count = len(PAIR)
    base = values[0]
    first = values[1:count + 1]
    doubled = values[count + 1:2 * count + 1]
    mixed = values[2 * count + 1:]
    diagonals = [[(w - 2 * v + b) / 2 for w, v, b in zip(hi, lo, base)]
                 for hi, lo in zip(doubled, first)]
    indices = tuple(combinations(range(count), 2))
    off_diagonals = [[w - u - v + b for w, u, v, b in zip(row, first[i], first[j], base)]
                     for (i, j), row in zip(indices, mixed)]
    monomials = [*((i, i) for i in range(count)), *indices]
    coeffs = list(zip(*(diagonals + off_diagonals)))
    for col, row in enumerate(coeffs):
        if sum(row) != base[col]:
            raise ValueError(f"P2 column {col + 1} fails its homogeneous constant constraint")
        for i in range(count):
            linear = sum(coef * ((i == a) + (i == b)) for (a, b), coef in zip(monomials, row))
            if first[i][col] != base[col] + linear + row[i]:
                raise ValueError(f"P2 column {col + 1} fails its homogeneous linear constraint")
    for control in (tuple(range(2, count + 2)), tuple((i * i % 37) + 2 for i in range(count))):
        observed = [sum(c * control[a] * control[b] for (a, b), c in zip(monomials, row))
                    for row in coeffs]
        actual = period_row(control)
        if observed != actual:
            col = next(i for i, pair in enumerate(zip(observed, actual)) if pair[0] != pair[1])
            raise ValueError(f"P2 column {col + 1} fails an unused exact point")
    words = [f"s{i}{j}" for i, j in PAIR]
    formulas = []
    for row in coeffs:
        terms = []
        for (a, b), coefficient in zip(monomials, row):
            if not coefficient:
                continue
            magnitude = "" if abs(coefficient) == 1 else f"({abs(coefficient)})*"
            operator = "-" if coefficient < 0 else "+"
            monomial = f"{words[a]}*{words[b]}"
            terms.append(operator + magnitude + monomial)
        formulas.append("".join(terms).lstrip("+") or "0")
    return ("{" + ",\n".join(formulas) + "}\n").encode("ascii")


def four_dimensional_gram(seed):
    rng = Random(seed)
    slopes = rng.sample(range(-23, 24), 7)
    left = [sp.Matrix([1, t]) for t in slopes]
    right = [sp.zeros(2, 1), sp.zeros(2, 1)] + [
        sp.Matrix([rng.randrange(1, 18), rng.randrange(-19, 20)]) for _ in range(5)
    ]
    partial = sum((a * b.T for a, b in zip(left[2:], right[2:])), sp.zeros(2))
    closure = sp.Matrix.hstack(*left[:2]).inv() * (-partial)
    right[0], right[1] = closure.row(0).T, closure.row(1).T
    momenta = [a * b.T for a, b in zip(left, right)]
    if any(p.det() for p in momenta) or sum(momenta, sp.zeros(2)) != sp.zeros(2):
        raise ValueError("Invalid on-shell spinor fixture")
    return sp.Matrix(7, 7, lambda i, j: (momenta[i] + momenta[j]).det())


def gram_fixtures():
    samples = []
    for seed in (1049, 1061):
        gram = four_dimensional_gram(seed)
        if gram.rank() != 4:
            raise ValueError("Expected a rank-four Gram matrix")
        samples.append({"name": f"4D-{seed}", "hard_gram": [[str(x) for x in row] for row in gram.tolist()]})
    generic, variables = mandelstam_ring(7)
    for seed in (1021, 1031, 1033):
        assigned = Random(seed).sample(range(101, 10007), 14)
        gram = generic.subs(dict(zip(variables.values(), assigned)))
        if gram.rank() != 6:
            raise ValueError("Expected a rank-six Gram matrix")
        samples.append({"name": f"generic_D-{seed}", "hard_gram": [[str(x) for x in row] for row in gram.tolist()]})
    return encode_json({"samples": samples})


def encode_json(values):
    return (json.dumps(values, indent=2, ensure_ascii=True) + "\n").encode("ascii")


def save(path, payload):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(payload)
    temporary.replace(path)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    start = perf_counter()
    utc = datetime.now(timezone.utc).isoformat()
    args.out.mkdir(parents=True, exist_ok=args.resume)
    if (args.out / "generation.json").exists():
        parser.error("Select an unfinished or unused output directory")
    periods = recover_period_polynomials(variation_values(args.out, args.resume))
    fixtures = gram_fixtures()
    for name, payload in (("canonical-p2.wl", periods), ("hard-grams.json", fixtures)):
        path = args.out / name
        if path.exists():
            if path.read_bytes() != payload:
                raise ValueError(f"A partially completed input does not match regeneration: {name}")
        else:
            save(path, payload)
    save(args.out / "generation.json", encode_json({
        "status": "PASS", "seconds": round(perf_counter() - start, 6),
        "started_utc": utc, "finished_utc": datetime.now(timezone.utc).isoformat(),
        "versions": {"python": sys.version.split()[0], "sympy": sp.__version__},
        "source_sha256": {name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                          for name in ("build_inputs.py", "generators.py")},
        "outputs": {"canonical-p2.wl": sha256(periods).hexdigest(),
                    "hard-grams.json": sha256(fixtures).hexdigest()},
        "periods": {"degree": 2, "coordinates": [f"s{i}{j}" for i, j in PAIR],
                    "columns": 120, "exact_interpolation_points": len(points()), "unused_control_points": 2,
                    "leading_kernel_identity_passed_at_each_point": True,
                    "homogeneity_constraints_passed": True},
        "gram_ranks": [4, 4, 6, 6, 6],
    }))
    print("Generated the period row and five Gram fixtures.", flush=True)


if __name__ == "__main__":
    main()
