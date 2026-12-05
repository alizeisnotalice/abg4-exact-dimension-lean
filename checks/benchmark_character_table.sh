#!/usr/bin/env zsh
set -eu

function replay {
  local cosine_name=$1
  local sine_name=$2
  printf '%s %s\n' "$cosine_name" "$sine_name"
  /usr/bin/time -p lake env lean --stdin <<LEAN
import ABG4.FixedCharacterPair
open ABG4.FixedCharacterPair ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def sampleIndices : List Nat := [0,3,8,12,17,22]
def sample (rows : List (ℤ × Box)) : List (ℤ × Box) :=
  sampleIndices.map fun i => rows.getD i (0,point 0)
set_option profiler true in
theorem cosine_comparisons : ∀ t ∈ sample cosData, covers t.2 ($cosine_name t.1) := by
  decide +kernel
set_option profiler true in
theorem sine_comparisons : ∀ t ∈ sample sinData, covers t.2 ($sine_name t.1) := by
  decide +kernel
#print axioms cosine_comparisons
#print axioms sine_comparisons
LEAN
}

replay cosModel sinModel
replay poweredCos poweredSin
