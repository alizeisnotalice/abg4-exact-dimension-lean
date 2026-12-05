"""Check the grouped shell cap on the directed R42 256-square probe."""

import hashlib
import inspect
import json
from pathlib import Path
import sys

from abg4_coarse_margin import PINNED, SOURCE


def grouped_span(function, original):
    source = inspect.getsource(function)
    if source.count(original) != 1:
        raise RuntimeError(f"cannot locate the pinned span in {function.__name__}")
    mode = "mode" if "mode.i" in original else "m"
    replacement = f"max_frequencies[{mode}.shell2]"
    exec(compile(source.replace(original, replacement), "<grouped-shell-probe>", "exec"),
         function.__globals__)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("pass one output JSON path")
    if sys.version_info[:3] != (3, 13, 18):
        raise RuntimeError("expected Python 3.13.18")
    for filename, digest in PINNED.items():
        if hashlib.sha256((SOURCE / filename).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"pinned source hash mismatch for {filename}")
    sys.path.insert(0, str(SOURCE))
    import verify_periodic as verifier

    if verifier.np.__version__ != "2.5.4":
        raise RuntimeError("expected NumPy 2.5.4")
    verifier.max_frequencies = dict(zip(verifier.SHELLS, (2, 3, 4, 5, 6, 6, 7, 8, 8, 9), strict=True))
    grouped_span(verifier.absolute_tail, "abs(mode.i) + abs(mode.j)")
    grouped_span(verifier.centered_raw, "(abs(m.i)+abs(m.j))")
    result = {"source_sha256": PINNED, "shell_caps": verifier.max_frequencies,
              "python": sys.version.split()[0], "numpy": verifier.np.__version__,
              "scope": "directed binary64 probe for the grouped span, not Lean integer replay",
              "receipt": verifier.audit(SOURCE / "seed.json", 256, 8, 2)}
    formatted = json.dumps(result, indent=2) + "\n"
    Path(sys.argv[1]).write_text(formatted)
    print(formatted, end="")
