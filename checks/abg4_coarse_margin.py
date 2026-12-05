"""Time-box small directed periodic audits against the exact R42 thresholds."""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

import numpy as np


SOURCE = Path(__file__).resolve().parents[1] / "certificates"
PINNED = {
    "verify_periodic.py": "82e8fafc1ca8e6dca9539ac060559382cc2d1ea303f7bd590653f03c7edf427a",
    "interval_cell.py": "548d67f5a8b3d1e44d92d49e27d47bfe8315f11034023374bde68585d6b832cb",
    "lattice_modes.py": "850199b6d33a7b0a49df9594b994350062cfb7464238de352cd4882f2021e121",
    "seed.json": "7b652baf57d18b9f2dd366a3e80fd216da15d0180d4029400dd6b1ef5fef3d13",
}
CHILD = """
import inspect
import json
from pathlib import Path
import sys
from interval_cell import I, interval, sqrt_interval
import verify_periodic as source

grid, rows, order = map(int, sys.argv[1:4])
kernel = sys.argv[4]
if kernel == 'periodic':
    # Reuse every directed derivative expression. Change the final enclosure
    # from an absolute maximum to an outward upper bound on the width.
    code = inspect.getsource(source.bounded_density_hessian)
    before = 'result += interval(second.absmax())'
    after = 'result += interval((interval(second.hi) - interval(second.lo)).hi)'
    if code.count(before) != 1:
        raise RuntimeError('cannot locate the pinned Hessian accumulator')
    exec(compile(code.replace(before, after), '<periodic-width-probe>', 'exec'), source.__dict__)

result = source.audit(Path('seed.json'), grid, rows, order)
if kernel == 'periodic':
    # The pinned audit multiplies by radius^2/6. The periodic signed kernel
    # multiplies the width by radius^2/(9 sqrt(3)).
    error = (interval(result['quadrature_error']) * 2 / (3 * sqrt_interval(interval(3)))).hi
    midpoint = I(*result['compensated_midpoint'])
    entropy = midpoint + I(-error, error)
    result['quadrature_error'] = float(error)
    result['entropy'] = [float(entropy.lo), float(entropy.hi)]
print(json.dumps(result))
"""


def probe(grid, rows, order, timeout, kernel):
    command = [sys.executable, "-B", "-c", CHILD, *map(str, (grid, rows, order)), kernel]
    start = time.monotonic()
    record = {"grid": grid, "rows": rows, "jet_order": order, "timeout_seconds": timeout, "kernel": kernel}
    try:
        child = subprocess.run(command, cwd=SOURCE, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        record.update(exit_status="timeout", stdout=(error.stdout or b"").decode(),
                      stderr=(error.stderr or b"").decode())
    else:
        record.update(exit_status=child.returncode, stdout=child.stdout.decode(), stderr=child.stderr.decode())
        if child.returncode == 0:
            receipt = json.loads(record["stdout"].splitlines()[-1])
            upper = Fraction.from_float(receipt["entropy"][1])
            record.update(receipt=receipt, entropy_upper_exact=str(upper),
                          strict_margin_exact=str(-Fraction(3549, 10**6) - upper),
                          strict_threshold_pass=upper < -Fraction(3549, 10**6),
                          negativity_pass=upper < 0)
    record["elapsed_seconds"] = time.monotonic() - start
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grids", nargs="+", type=int, choices=(32, 64, 128, 256, 512), default=(32, 64, 128))
    parser.add_argument("--orders", nargs="+", type=int, choices=(1, 2), default=(1, 2))
    parser.add_argument("--rows", type=int, default=8)
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--kernel", choices=("absolute", "periodic"), default="absolute")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.rows < 1 or args.timeout < 1:
        parser.error("--rows and --timeout must be positive")
    for filename, expected in PINNED.items():
        if hashlib.sha256((SOURCE / filename).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"pinned source hash mismatch for {filename}")
    if sys.version_info[:3] != (3, 13, 18) or np.__version__ != "2.5.4":
        raise RuntimeError("expected Python 3.13.18 and NumPy 2.5.4")
    result = {"source": str(SOURCE), "sha256": PINNED, "executable": sys.executable,
              "python": sys.version.split()[0], "numpy": np.__version__, "stages": []}
    for grid in args.grids:
        for order in args.orders:
            stage = probe(grid, args.rows, order, args.timeout, args.kernel)
            result["stages"].append(stage)
            args.output.write_text(json.dumps(result, indent=2) + "\n")
            print(grid, order, stage["exit_status"], stage.get("receipt", {}).get("entropy"),
                  round(stage["elapsed_seconds"], 3), flush=True)
