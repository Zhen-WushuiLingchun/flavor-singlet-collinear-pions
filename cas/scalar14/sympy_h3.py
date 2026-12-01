"""Rebuild the cubic disk/Cayley identity and reduce its localized residual."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from fractions import Fraction
from gzip import GzipFile, open as gzip_open
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import lcm, prod
from pathlib import Path
import re
import sys
from time import perf_counter

import sympy as sp

from generators import CayleyDiagrams, kernel_terms, mandelstam_ring, source_vertex, split_gram
from polynomials import PolynomialReader, accumulate, denominator_key, grouped, list_items, poly_hash


HERE = Path(__file__).resolve().parent
INPUTS = ("canonical-p2.wl", "hard-grams.json")
SOURCES = ("generators.py", "polynomials.py", "sympy_h3.py")
PERMUTATIONS = tuple(permutations(range(1, 6)))
HARD_WORDS = tuple((0,) + p for p in PERMUTATIONS)
ORDERS = tuple(w + (6, 7) for w in HARD_WORDS)
ORDER_INDEX = {w: i for i, w in enumerate(ORDERS)}


def canonical_json(data):
    return json.dumps(data, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode("ascii")


def file_sha256(path):
    with path.open("rb") as stream:
        return sha256(stream.read()).hexdigest()


def write_json(path, payload, compressed=False):
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("wb") as stream:
        if compressed:
            with GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as archive:
                archive.write(canonical_json(payload))
        else:
            stream.write(canonical_json(payload) + b"\n")
    temporary.replace(path)


class Checkpoints:
    def __init__(self, path, resume, inputs):
        self.path = path
        if resume:
            if not path.is_dir():
                raise ValueError("Resume requires an existing output directory")
        else:
            path.mkdir(parents=True, exist_ok=False)
        self.resume = resume
        self.binding = {
            "python": sys.version.split()[0],
            "sympy": sp.__version__,
            "input_and_source_sha256": {key: file_sha256(p) for key, p in replay_files(inputs).items()},
        }
        self.completed = {}

    def run(self, name, compute):
        path = self.path / f"{name}.json.gz"
        if self.resume and path.exists():
            with gzip_open(path, "rb") as stream:
                checkpoint = json.load(stream)
            if (
                checkpoint["binding"] != self.binding
                or checkpoint["stage"] != name
                or sha256(canonical_json(checkpoint["data"])).hexdigest() != checkpoint["sha256"]
            ):
                raise ValueError(f"Checkpoint binding or payload mismatch in {name}")
            print(f"{name} checkpoint verified", flush=True)
        else:
            started = perf_counter()
            data = compute()
            checkpoint = {
                "binding": self.binding, "stage": name, "data": data,
                "sha256": sha256(canonical_json(data)).hexdigest(),
                "seconds": round(perf_counter() - started, 6),
            }
            write_json(path, checkpoint, compressed=True)
            print(f"{name} completed ({checkpoint['seconds']} seconds)", flush=True)
        self.completed[name] = {k: checkpoint[k] for k in ("sha256", "seconds")}
        self.binding = self.binding | {"predecessor": checkpoint["sha256"]}
        return checkpoint["data"]


def encode_terms(terms):
    return [[str(num), [str(den) for den in ds]] for num, ds in terms]


def decode_terms(terms, reader):
    return [(reader(num), [reader(den) for den in ds]) for num, ds in terms]


def replay_files(inputs):
    return {f"inputs/{p}": inputs / p for p in INPUTS} | {p: HERE / p for p in SOURCES}


def reconstruct(inputs):
    hard, coordinates = mandelstam_ring(7)
    reader = PolynomialReader([str(symbol) for symbol in coordinates.values()])
    ring = reader.ring
    gram = split_gram(hard)
    cayley = CayleyDiagrams(gram)
    diagrams = [
        [(reader(str(num)), [reader(str(den)) for den in ds]) for num, ds in cayley.amplitude(order)]
        for order in ORDERS
    ]
    periods = list_items((inputs / INPUTS[0]).read_text(encoding="utf-8"))
    if len(periods) != len(ORDERS):
        raise ValueError("Expected the complete 120-column period row")
    symbols = sorted(set(re.findall(r"s\d+", " ".join(periods))))
    nonzero = [(p, coefficient) for p, coefficient in zip(PERMUTATIONS, periods) if coefficient != "0"]
    row = [ring.zero for _ in ORDERS]
    for order, sign, sine, phase in kernel_terms(gram, HARD_WORDS[0]):
        q, e = reader(str(sine)), reader(str(phase))
        row[ORDER_INDEX[order]] += sign * (-q * e**2 - q**3 / 3)
        aliases = {}
        for symbol in symbols:
            word = [order[int(i) - 1] for i in symbol[1:]]
            aliases[symbol] = reader(str(sum(gram[i, j] for i, j in combinations(word, 2))))
        names, reader.names = reader.names, aliases
        remapped = [reader(coefficient) for _, coefficient in nonzero]
        reader.names = names
        for (p, _), coefficient in zip(nonzero, remapped):
            column = ORDER_INDEX[(0,) + tuple(order[i] for i in p) + (6, 7)]
            row[column] += sign * q * coefficient / 3
    t = tuple(hard[i, 6] for i in range(6))
    contact = reader(str(source_vertex(t)))
    exchanges = []
    for r in range(6):
        a, b = (HARD_WORDS[0] * 2)[r:r + 3], (HARD_WORDS[0] * 2)[r + 3:r + 6]
        inflow = sum(t[i] for i in a)
        numerator = reader(str(-hard[a[0], a[2]] * source_vertex((inflow,) + tuple(t[i] for i in b))))
        denominator = reader(str(sum(hard[i, j] for i, j in combinations(a, 2))))
        exchanges.append((numerator, [denominator]))
    return {
        "variables": [str(name) for name in reader.gens],
        "diagrams": [encode_terms(graphs) for graphs in diagrams],
        "H3": [str(poly) for poly in row],
        "chiral": {"contact": str(contact), "exchange_terms": encode_terms(exchanges)},
    }


def from_key(ring, key):
    return ring.from_dict({monomial: ring.domain.from_sympy(sp.Rational(coefficient))
                           for monomial, coefficient in key})


def group_residual(generated, reader):
    diagrams = [decode_terms(word, reader) for word in generated["diagrams"]]
    rows = [reader(value) for value in generated["H3"]]
    terms = [(coefficient * numerator, ds)
             for coefficient, word in zip(rows, diagrams) for numerator, ds in word]
    terms.append((-reader(generated["chiral"]["contact"]), []))
    terms.extend(decode_terms(generated["chiral"]["exchange_terms"], reader))
    return grouped(terms, reader)


def native_denominator_order(poly):
    # The native proof sorts InputForm text. Here all normalized factors have
    # coefficients in {-1, 0, 1}. Wolfram orders the symbol names first, then signs.
    if any(abs(coefficient) != 1 for coefficient in poly.values()):
        raise ValueError(f"Unexpected coefficient in normalized linear factor: {poly}")
    text = str(poly)
    return re.sub(r"[^a-z0-9]", "", text), tuple(char == "+" for char in text if char in "+-")


def divide_level(groups, reader, count, output):
    steps = []
    for key in list(groups):
        if len(key) != count:
            continue
        numerator = groups.pop(key)
        denominators = sorted((from_key(reader.ring, den) for den in key), key=native_denominator_order)
        basis = denominators.copy()
        if count == 2:
            ratio = basis[1].get(basis[0].LM, reader.ring.domain.zero) / basis[0].LC
            basis[1] -= ratio * basis[0]
            if not basis[1]:
                raise ValueError(f"Repeated proportional denominators: {denominators}")
        if numerator:
            quotients, remainder = numerator.div(basis)
        else:
            quotients, remainder = [reader.ring.zero] * count, reader.ring.zero
        if count == 2:
            quotients[0] -= ratio * quotients[1]
        residual = numerator - sum((d * q for d, q in zip(denominators, quotients)), reader.ring.zero)
        if residual or remainder:
            witness = {
                "denominators": [str(den) for den in denominators],
                "residual_coefficient": first_term(residual),
                "remainder_coefficient": first_term(remainder),
            }
            write_json(output / "sympy-mismatch.json", witness)
            raise ValueError(f"Nonzero polynomial division residual: {witness}")
        steps.append({
            "denominators": [str(d) for d in denominators],
            "numerator": str(numerator), "quotients": [str(q) for q in quotients],
            "remainder": "0", "residual_terms": 0,
        })
        for i, quotient in enumerate(quotients):
            accumulate(groups, denominator_key(denominators[:i] + denominators[i + 1:]), quotient)
    remaining = [(numerator, [from_key(reader.ring, d) for d in key])
                 for key, numerator in groups.items()]
    return {"steps": steps, "remaining": encode_terms(remaining)}


def first_term(poly):
    if not poly:
        return None
    monomial, coefficient = poly.terms()[0]
    return [list(monomial), str(coefficient)]


def polynomial_evaluator(polys, scale):
    subs = {
        monomial: tuple((i, k) for i, k in enumerate(monomial) if k)
        for monomial in set().union(*(poly.keys() for poly in polys))
    }
    integer_coefficients = {
        id(poly): (sum(poly.LM), [(m, int(c * scale)) for m, c in poly.items()])
        for poly in polys if poly
    }

    def at(point):
        common = lcm(*(value.denominator for value in point))
        integers = [int(value * common) for value in point]
        powers = {m: prod(integers[i] ** k for i, k in factors) for m, factors in subs.items()}
        def eval_poly(poly):
            if not poly:
                return Fraction(0)
            degree, terms = integer_coefficients[id(poly)]
            return Fraction(sum(c * powers[m] for m, c in terms), scale * common**degree)
        return eval_poly

    return at


def evaluate_samples(generated, reader, output, inputs):
    pairs = list(combinations(range(6), 2))[:-1]
    diagrams = [decode_terms(word, reader) for word in generated["diagrams"]]
    rows = [reader(value) for value in generated["H3"]]
    contact = reader(generated["chiral"]["contact"])
    exchanges = decode_terms(generated["chiral"]["exchange_terms"], reader)
    polys = rows + [contact] + [p for terms in [*diagrams, exchanges] for num, ds in terms for p in [num, *ds]]
    for poly in polys:
        if poly and any(sum(m) != sum(poly.LM) for m in poly):
            raise ValueError("Sample evaluator expects homogeneous polynomials")
    scale = lcm(*(int(coefficient.denominator) for poly in polys for coefficient in poly.values()))
    at = polynomial_evaluator(polys, scale)
    cases = []
    with (inputs / INPUTS[1]).open(encoding="utf-8") as file:
        samples = json.load(file)["samples"]
    for item in samples:
        gram = [[Fraction(x) for x in row] for row in item["hard_gram"]]
        if len(gram) != 7 or any(len(row) != 7 for row in gram):
            raise ValueError("Expected a seven-leg Gram matrix")
        if any(gram[i][j] != gram[j][i] for i in range(7) for j in range(7)) or any(
            gram[i][i] or sum(gram[i]) for i in range(7)
        ):
            raise ValueError("Inconsistent massless conserved Gram matrix")
        u = at([gram[i][j] for i, j in pairs])
        cayley = [sum(u(n) / prod(u(d) for d in ds) for n, ds in word) for word in diagrams]
        disk_values, chiral_values = [], []
        for order in HARD_WORDS:
            sample_at = at([gram[order[i]][order[j]] for i, j in pairs])
            columns = [ORDER_INDEX[tuple(order[i] for i in column[:6]) + (6, 7)] for column in ORDERS]
            disk = sum(sample_at(r) * cayley[i] for r, i in zip(rows, columns))
            chiral = sample_at(contact) - sum(sample_at(n) / sample_at(ds[0]) for n, ds in exchanges)
            if disk != chiral:
                witness = {"point": item["name"], "hard_word": [i + 1 for i in order],
                           "disk": str(disk), "chiral": str(chiral), "residual": str(disk - chiral)}
                write_json(output / "sympy-mismatch.json", witness)
                raise ValueError(f"Nonzero exact sample residual: {witness}")
            disk_values.append(str(disk))
            chiral_values.append(str(chiral))
        cases.append({"name": item["name"], "disk": disk_values, "contact_and_exchange": chiral_values})
    return {"hard_words": [[i + 1 for i in w] for w in HARD_WORDS], "samples": cases}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, default=HERE / "inputs")
    parser.add_argument("--resume", action="store_true", help="Reuse verified completed stages")
    args = parser.parse_args()
    started = perf_counter()
    started_utc = datetime.now(timezone.utc).isoformat()
    state = Checkpoints(args.out, args.resume, args.inputs)
    generated = state.run("reconstructed", lambda: reconstruct(args.inputs))
    reader = PolynomialReader(generated["variables"])
    two = state.run("two-pole", lambda: divide_level(group_residual(generated, reader), reader, 2, args.out))

    def finish():
        groups = {denominator_key(ds): num for num, ds in decode_terms(two["remaining"], reader)}
        return divide_level(groups, reader, 1, args.out)

    one = state.run("one-pole", finish)
    remaining = one["remaining"]
    if len(remaining) != 1 or remaining[0] != ["0", []]:
        witness = {"remaining_denominator_groups": len(remaining),
                   "terms": [{"denominators": ds, "leading_coefficient": first_term(reader(num))}
                             for num, ds in remaining[:1]]}
        write_json(args.out / "sympy-mismatch.json", witness)
        raise ValueError(f"Nonzero final polynomial residual: {witness}")
    samples = state.run("samples", lambda: evaluate_samples(generated, reader, args.out, args.inputs))
    payload = {
        "status": "PASS", "engine": "SymPy", "python": sys.version.split()[0], "sympy": sp.__version__,
        "started_utc": started_utc, "finished_utc": datetime.now(timezone.utc).isoformat(),
        "seconds": round(perf_counter() - started, 6), "checkpoints": state.completed,
        "variables": generated["variables"], "hard_order": list(range(1, 7)),
        "cayley_column_count": len(generated["diagrams"]),
        "graphs_per_column": [len(graphs) for graphs in generated["diagrams"]],
        "h3_coefficient_sha256": [poly_hash(reader(poly)) for poly in generated["H3"]],
        "division_steps": {"two_pole": len(two["steps"]), "one_pole": len(one["steps"])},
        "polynomial_remainder": "0", "exact_samples": samples,
    }
    result = args.out / "sympy.json"
    if result.exists() and args.resume:
        with result.open("rb") as stream:
            existing = json.load(stream)
        elapsed_fields = {"seconds", "started_utc", "finished_utc"}
        if any(existing.get(key) != value for key, value in payload.items() if key not in elapsed_fields):
            raise ValueError("Existing completion differs from the verified checkpoints")
    else:
        write_json(result, payload)
    print(f"Symbolic residual zero. {len(two['steps']) + len(one['steps'])} zero division residuals.", flush=True)


if __name__ == "__main__":
    main()
