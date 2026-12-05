"""Emit a sparse exact fourth-expression checkpoint table for the parent pilot."""

import json
from pathlib import Path
import re

from generate_r42_fourth_first_trace import Trie
from replay_r42_fourth_cells import NODE, replay


def main():
    here = Path(__file__).resolve().parent
    dag = json.loads((here / 'fourth-expr-dag.json').read_text())
    data = (here.parent / 'ABG4/FixedR42ParentPilotData.lean').read_text()
    rows = re.search(r'def raw0_0 : RawTable := \[([^\]]*)\]', data)[1]
    readings = {(int(x), int(y), int(z)): (int(lo), int(hi)) for x, y, z, lo, hi in NODE.findall(rows)}
    nodes = dag['nodes']
    saved = {i for j, (op, *args) in enumerate(nodes) if op not in {'arg', 'rat'}
             for i in args if i // 32 != j // 32}
    saved.update((dag['u'], dag['v']))
    trace = Trie()
    values = replay(readings, nodes)
    for i in sorted(saved):
        trace.insert(i, values[i])
    print('''module

public import ABG4.FixedR42ParentPilotData
public import ABG4.FixedExprCheckpoint
public import ABG4.FixedR42ParentReplay

@[expose] public section
namespace ABG4.FixedR42ParentPilot
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedExprCertificate ABG4.FixedR42Parent

private def fourthTrace : Trie (Fixed precision) :=''')
    print(trace.to_lean(1))
    print('''
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem fourth_from_literal_raw : fourthFixed precision
    (parentCache c0_0 raw0_0) =
    some fourth0_0 := by
  apply fourthProgram.evalWithCheckpoints_sound (W := fun i => fourthTrace.get i.bits)
  decide +kernel

end ABG4.FixedR42ParentPilot''')


if __name__ == '__main__':
    main()
