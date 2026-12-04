"""Replay the archived directed integrals and all rational transfer comparisons."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys


ROOT = Path(__file__).resolve().parent
HASHES = {
    "seed.json": "7b652baf57d18b9f2dd366a3e80fd216da15d0180d4029400dd6b1ef5fef3d13",
    "interval17.json": "70b82a6f362ad6b66118d430a8a8c752e22e55fb969fdc1ed189f03bcf0b0cc0",
    "interval28.json": "6ee997a820cbc7fbfa3ab246ba8440ac251f8972cb96fac07bf17db3e85d071b",
}


def verify_hash(file, expected):
    actual = sha256(file.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f"unexpected digest for {file.name}: {actual}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrate", action="store_true", help="recompute both 1024² directed grids")
    args = parser.parse_args()
    for name, expected in HASHES.items():
        verify_hash(ROOT / name, expected)
    workspace = TemporaryDirectory(prefix="abg4-periodic-") if args.integrate else nullcontext()
    with workspace as tmp:
        for rows in (17, 28):
            name = f"interval{rows}.json"
            receipt = ROOT / name
            if args.integrate:
                receipt = Path(tmp) / name
                run([sys.executable, "-B", ROOT / "verify_periodic.py", ROOT / "seed.json",
                     "--grid", "1024", "--rows", str(rows), "--jet-order", "2", "--output", receipt],
                    check=True)
                verify_hash(receipt, HASHES[name])
            run([sys.executable, "-B", ROOT / "verify.py", receipt], check=True)
    run([sys.executable, "-B", ROOT / "verify_mixed_hypotheses.py"], check=True)
    run([sys.executable, "-B", ROOT / "cone.py"], check=True)


if __name__ == "__main__":
    main()
