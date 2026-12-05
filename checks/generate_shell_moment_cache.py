"""Convert the untrusted two-cell integer enclosure TSV into Lean data."""
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / "checks/r42-pair-shell-cache.tsv"

parts = [
    "module\n\npublic import ABG4.ShellMomentPairModel\n\n@[expose] public section\n"
    "namespace ABG4.ShellMomentPairModel\n"
    "open ABG4.RowReplayPair ABG4.DyadicInterval\n\n"
]
tables = defaultdict(lambda: defaultdict(list))
for row in CACHE.read_text().splitlines():
    kind, b, m, *values = row.split("\t")
    assert b in ("false", "true")
    int(m)
    keys, lo, hi = values[:-2], values[-2], values[-1]
    assert int(lo) <= int(hi)
    assert len(keys) == (2 if kind == "moment" else 1)
    list(map(int, keys))
    key_expr = f"({','.join(keys)})" if kind == "moment" else keys[0]
    tables[kind][b, m].append(f"({key_expr},⟨{lo},{hi}⟩)")
for kind, key_type in [("moment", "(ℕ × ℕ)"), ("factor", "ℕ")]:
    parts.append(f"def {kind}Table : Bool → ℕ → List ({key_type} × Fixed precision)\n")
    for (b, m), rows in tables[kind].items():
        parts.append(f"  | {b}, {m} => [\n    " + ",\n    ".join(rows) + "]\n")
    parts.append("  | _, _ => []\n\n")
parts.append("end ABG4.ShellMomentPairModel\n")
(ROOT / "ABG4/ShellMomentPairData.lean").write_text("".join(parts))
