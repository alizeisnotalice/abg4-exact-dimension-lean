"""Generate the untrusted instruction trace for one R42 cell from its literal inputs."""

import argparse
import json
from pathlib import Path

from replay_r42_fourth_cells import CELL, NODE, replay


class Trie:
    def __init__(self):
        self.value = None
        self.children = [None, None]

    def insert(self, index, value):
        node = self
        while index:
            bit = index % 2
            if node.children[bit] is None:
                node.children[bit] = Trie()
            node = node.children[bit]
            index //= 2
        node.value = value

    def to_lean(self, depth=0):
        spaces = "  " * depth
        value = f"(some ⟨{self.value[0]},{self.value[1]}⟩)" if self.value is not None else "none"
        children = [c.to_lean(depth + 1) if c is not None else "  " * (depth + 1) + ".empty"
                    for c in self.children]
        return f"{spaces}(.node {value}\n" + "\n".join(children) + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--segment-size", type=int, default=0,
                        help="persist only values referenced in a later segment")
    parser.add_argument("--slot", type=int, choices=range(8), default=0,
                        help="column index in the first eight-cell block")
    args = parser.parse_args()
    segment, slot = args.segment_size, args.slot
    if segment < 0:
        parser.error("segment size must be nonnegative")
    here = Path(__file__).resolve().parent
    dag = json.loads((here / "fourth-expr-dag.json").read_text())
    inputs = (here.parent / "ABG4/FixedR42EntropyCells.lean").read_text()
    _, _, _, rows = next(item for item in CELL.findall(inputs)
                          if item[0] == "0" and int(item[1]) == slot)
    inputs = {(int(x), int(y), int(z)): (int(lo), int(hi)) for x, y, z, lo, hi in NODE.findall(rows)}
    nodes = dag["nodes"]
    trie = Trie()
    if segment:
        saved = {i for j, (op, *args) in enumerate(nodes) if op not in {"arg", "rat"}
                 for i in args if i // segment != j // segment}
        saved.update([dag["u"], dag["v"]])
    else:
        saved = set(range(len(nodes)))
    for i, box in enumerate(replay(inputs, nodes)):
        if i in saved:
            trie.insert(i, box)
    source = """module

public import ABG4.FixedR42EntropyCells
public import ABG4.FixedExprWitness

@[expose] public section
namespace ABG4.FixedR42EntropyCells
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedExprCertificate
  ABG4.FixedR42EntropyStage

set_option maxRecDepth 30000

private def firstTrace : Trie (Fixed precision) :="""
    checks = """
set_option maxHeartbeats 0 in
set_option profiler true in
private theorem firstTraceCheck :
    fourthProgram.verify (cacheRaw c0_0 raw0_0) (fun i => firstTrace.get i.bits) =
      some (box0_0.u, box0_0.v) := by
  decide +kernel

theorem firstFourthFromTrace :
    fourthFixed precision (cacheRaw c0_0 raw0_0) = some (box0_0.u, box0_0.v) :=
  fourthProgram.verify_sound firstTraceCheck

end ABG4.FixedR42EntropyCells"""
    if segment:
        source = source.replace("ABG4.FixedExprWitness", "ABG4.FixedExprCheckpoint")
        checks = checks.replace("fourthProgram.verify", "fourthProgram.evalWithCheckpoints")
        checks = checks.replace("firstFourthFromTrace", "firstFourthFromCheckpoints")
    else:
        source = source.replace("private def firstTrace", "def firstTrace")
        checks = checks.replace("private theorem firstTraceCheck", "theorem firstTraceCheck")
    if slot:
        source = source.replace("public import ABG4.FixedR42EntropyCells",
                                "public import ABG4.FixedR42EntropyFirstMidpoints")
        source = source.replace("firstTrace", f"trace{slot}")
        checks = checks.replace("firstTrace", f"trace{slot}")
        checks = checks.replace("c0_0", f"c0_{slot}").replace("raw0_0", f"raw0_{slot}").replace("box0_0", f"box0_{slot}")
        name = f"fourth{slot}"
        checks = checks.replace("firstFourthFromCheckpoints", name).replace("firstFourthFromTrace", name)
        checks = checks.replace("end ABG4.FixedR42EntropyCells", f"""set_option maxHeartbeats 0 in
set_option profiler true in
theorem rawGuard{slot} : RawGuard c0_{slot} raw0_{slot} := by
  decide +kernel

theorem entropyGuard{slot} : ABG4.FixedR42EntropyBudget.EntropyGuard c0_{slot} box0_{slot} :=
  from_stages rawGuard{slot} midpoint{slot} {name}

end ABG4.FixedR42EntropyCells""")
    print(source)
    print(trie.to_lean(1))
    print(checks)

if __name__ == "__main__":
    main()
