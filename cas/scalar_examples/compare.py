"""Compare two exact runs against each other and the published coefficients."""
import argparse
import json
from pathlib import Path


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sympy", type=Path)
    parser.add_argument("wolfram", type=Path)
    args = parser.parse_args()
    sympy = load(args.sympy)
    wolfram = load(args.wolfram)
    reference = load(Path(__file__).with_name("replay-receipt.json"))
    for name in ("adler", "weak_contact", "soft_scaling"):
        if not sympy[name] == wolfram[name] == reference["sympy"][name]:
            raise ValueError(f"{name}: exact outputs differ")
    print("The two native runs agree with the published residuals and coefficients.")


if __name__ == "__main__":
    main()
