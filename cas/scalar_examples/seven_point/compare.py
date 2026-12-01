"""Compare the seven-point native outputs with the recorded exact results."""
import argparse
import json
from pathlib import Path


DISK_FIELDS = ("case", "finite", "principal", "C_columns_with_principal_part",
               "nonzero_weighted_columns_constant")
SPLITTING_FIELDS = ("x_plus_y_conservation", "free_coordinates_and_residual")


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def select(values, fields):
    return {field: values[field] for field in fields}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    receipt = load(Path(__file__).with_name("replay-receipt.json"))
    disk_outputs = [load(args.output_directory / f"disk-{engine}.json") for engine in ("sympy", "wolfram")]
    exact_disk = [[select(record, DISK_FIELDS) for record in output["cases"]] for output in disk_outputs]
    if not exact_disk[0] == exact_disk[1] == receipt["disk"]["common_values"]:
        raise ValueError("The exact disk coefficients or column counts differ")
    sympy_fields = (*DISK_FIELDS, "source", "charges", "pion_channels", "raw_graphs_with_zero_den")
    if [select(case, sympy_fields) for case in disk_outputs[0]["cases"]] != receipt["disk"]["sympy"]["cases"]:
        raise ValueError("The independent source values or raw diagram counts differ")

    splitting = [load(args.output_directory / f"splitting-{engine}.json") for engine in ("sympy", "wolfram")]
    for name in SPLITTING_FIELDS:
        if not splitting[0][name] == splitting[1][name] == receipt["splitting"][name]:
            raise ValueError(f"The exact splitting output differs in {name}")
    print("Five disk values and all seven symbolic splitting checks agree exactly.")


if __name__ == "__main__":
    main()
