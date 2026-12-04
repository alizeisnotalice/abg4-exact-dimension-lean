#!/usr/bin/env zsh
set -eu

function replay {
  local model_name=$1
  printf '%s\n' "$model_name"
  /usr/bin/time -p lake env lean --stdin <<LEAN
import ABG4.FixedCenterReplayPair
open ABG4.RowReplayPair ABG4.RowReplay ABG4.FixedCenterReplayPair ABG4.ModalPartialJet ABG4.RealInterval
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def sampleIndices : List Nat := [0,5,11,18,29,42]
def sample (b : Bool) : List (Index × Box) :=
  sampleIndices.map fun i => (jetData b).getD i (zero,point 0)
theorem sample_comparisons (b : Bool) : ∀ t ∈ sample b,
    covers (coverMargin t.2) ($model_name b t.1) := by
  cases b <;> decide +kernel
#print axioms sample_comparisons
LEAN
}

replay centerJet
replay fixedModel
