"""Evaluate the exported Lean fourth expressions on the pinned directed grid."""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import time

import numpy as np

import abg4_fourth_jet as fourth_jet
from interval_cell import interval, log_interval, sum_enclosed


class FourthExpressions:
    """Evaluate each distinct node once on the same raw intervals as the jet audit."""

    def __init__(self, data):
        self.nodes = data["nodes"]
        self.outputs = (data["u"], data["v"])
        for i, (tag, *args) in enumerate(self.nodes):
            if tag not in ("arg", "rat") and not all(0 <= a < i for a in args):
                raise ValueError(f"non-topological node {i}")
        self.width_sum = [interval(0), interval(0)]
        self.width_peak = [0.0, 0.0]

    def __call__(self, raw, vertical):
        raw[0, 0, 1] = vertical
        values = []
        for tag, *args in self.nodes:
            if tag == "arg":
                value = raw[tuple(args)]
            elif tag == "rat":
                value = interval(Fraction(*args))
            elif tag == "add":
                value = values[args[0]] + values[args[1]]
            elif tag == "mul":
                value = values[args[0]] * values[args[1]]
            elif tag == "neg":
                value = -values[args[0]]
            elif tag == "sq":
                value = values[args[0]].square()
            elif tag == "inv":
                value = 1 / values[args[0]]
            elif tag == "log":
                value = log_interval(values[args[0]])
            else:
                raise ValueError(f"unknown Lean node tag {tag}")
            values.append(value)

        total = interval(0)
        for axis, node in enumerate(self.outputs):
            enclosure = values[node]
            if not np.isfinite(enclosure.lo).all() or not np.isfinite(enclosure.hi).all():
                raise ArithmeticError("nonfinite fourth-expression enclosure")
            width = (interval(enclosure.hi) - interval(enclosure.lo)).hi
            self.width_sum[axis] += sum_enclosed(interval(width))
            self.width_peak[axis] = max(self.width_peak[axis], float(width.max()))
            total += interval(enclosure.absmax())
        return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dag", type=Path, default=Path(__file__).with_name("fourth-expr-dag.json"))
    parser.add_argument("--grid", type=int, choices=(128, 256, 512), default=256)
    parser.add_argument("--block-cells", type=int, default=2048)
    parser.add_argument("--rows", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.block_cells < 1 or (args.rows is not None and args.rows < 1):
        parser.error("positive block size and row limits are required")

    payload = args.dag.read_bytes()
    evaluator = FourthExpressions(json.loads(payload))
    start = time.monotonic()
    fourth_jet.fourth_density = evaluator
    report = fourth_jet.audit(args.grid, args.block_cells, args.rows)
    report.update(
        expression_sha256=hashlib.sha256(payload).hexdigest(),
        directed_raw_runner_sha256=hashlib.sha256(Path(fourth_jet.__file__).read_bytes()).hexdigest(),
        dag_nodes=len(evaluator.nodes),
        fourth_mean_width_upper=[float((w / report["cells"]).hi) for w in evaluator.width_sum],
        fourth_peak_width_upper=evaluator.width_peak,
        fourth_average_strictly_below_755=Fraction(report["fourth_bound_average_upper"]) < 755,
        wall_seconds=time.monotonic() - start,
    )
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
