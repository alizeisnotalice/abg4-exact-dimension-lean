"""Independent integer replay of both fourth endpoints from each proposed raw table."""

from collections import Counter
import json
from pathlib import Path
import re
import sys

D = 1 << 80
HERE = Path(__file__).resolve().parent
NODE = re.compile(r"\(⟨(\d+),(\d+),(\d+)⟩,⟨(-?\d+),(-?\d+)⟩\)")
CELL = re.compile(r"def box(\d+)_(\d+) : CellBounds := ⟨(.*?)⟩\ndef raw\1_\2 : RawTable := \[([^\]]*)\]")
BOX = re.compile(r"⟨(-?\d+),(-?\d+)⟩")


def ceil_div(n, d):
    return -(-n // d)


def ratio(n, d):
    return n * D // d, ceil_div(n * D, d)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    products = [x * y for x in a for y in b]
    return min(products) // D, ceil_div(max(products), D)


def square(a):
    products = [x * x for x in a]
    lo = 0 if a[0] <= 0 <= a[1] else min(products)
    return lo // D, ceil_div(max(products), D)


def inv(a):
    if a[1] < 0:
        return neg(inv(neg(a)))
    assert a[0] > 0, a
    return D**2 // a[1], ceil_div(D**2, a[0])


def log_poly(a):
    sq = mul(a, a)
    sum_poly = (0, 0)
    for j in range(21, -1, -1):
        sum_poly = add(ratio(1, 2*j + 1), mul(sq, sum_poly))
    lo, hi = mul(add(a, a), sum_poly)
    err = ceil_div(D, 4 * 3**43)
    return lo - err, hi + err


def log_endpoint(n, log_two):
    assert n > 0, n
    e = n.bit_length() - 1 - 80
    num, den = (n, D * 2**e) if e >= 0 else (n * 2**(-e), D)
    assert den <= num <= 2*den
    scaled = sorted(e*x for x in log_two)
    return add(log_poly(ratio(num - den, num + den)), scaled)


def log(a, log_two):
    return log_endpoint(a[0], log_two)[0], log_endpoint(a[1], log_two)[1]


def replay(raw, nodes):
    results = []
    log_two = log_poly(ratio(1, 3))
    binary = {"add": add, "mul": mul}
    unary = {"neg": neg, "sq": square, "inv": inv, "log": lambda a: log(a, log_two)}
    for op, *args in nodes:
        if op == "arg":
            result = raw[tuple(args)]
        elif op == "rat":
            result = ratio(*args)
        elif op in binary:
            a, b = args
            result = binary[op](results[a], results[b])
        else:
            result = unary[op](results[args[0]])
        results.append(result)
    return results


def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / "ABG4/FixedR42EntropyCells.lean"
    dag = json.loads((HERE / "fourth-expr-dag.json").read_text())
    nodes = dag["nodes"]
    roots = [dag["u"], dag["v"]]
    replayed = []
    total = [0, 0]
    for group, slot, result, rows in CELL.findall(source.read_text()):
        raw = {}
        for x, y, z, lo, hi in NODE.findall(rows):
            key = int(x), int(y), int(z)
            assert key not in raw
            raw[key] = int(lo), int(hi)
        midpoint, expected_u, expected_v = [tuple(map(int, bounds)) for bounds in BOX.findall(result + "⟩")]
        values = replay(raw, nodes)
        assert [values[r] for r in roots] == [expected_u, expected_v], (group, slot)
        replayed.append((int(group), int(slot)))
        total[0] += midpoint[1]
        total[1] += sum(max(abs(lo), abs(hi)) for lo, hi in (expected_u, expected_v))
    assert replayed
    fanout = Counter(x for op, *args in nodes if op not in {"arg", "rat"} for x in args)
    cut_counts = {k: sum(1 for i in fanout if any(i in args and i // k != j // k
        for j, (op, *args) in enumerate(nodes) if op not in {"arg", "rat"})) for k in (16, 32, 64, 128)}
    print(json.dumps({"precision": 80, "cells": replayed, "instructions": len(nodes),
                      "midpoint_sum_upper": total[0], "fourth_sum_upper": total[1],
                      "cross_segment_live_values": cut_counts}, sort_keys=True))


if __name__ == "__main__":
    main()
