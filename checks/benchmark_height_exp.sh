#!/usr/bin/env zsh
set -eu

function replay {
  local model_name=$1
  printf '%s\n' "$model_name"
  /usr/bin/time -p lake env lean --stdin <<LEAN
import ABG4.QuantizedHeightExpPair
open ABG4.RowReplayPair ABG4.RowReplay ABG4.QuantizedHeightExpPair
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option profiler true in
theorem center_comparisons (b : Bool) : ∀ t ∈ centerData b,
    covers t.2 ($model_name (proposal b).z t.1) := by
  cases b <;> decide +kernel
set_option profiler true in
theorem lower_comparisons (b : Bool) : ∀ t ∈ lowerData b,
    covers t.2 ($model_name (proposal b).lo t.1) := by
  cases b <;> decide +kernel
#print axioms center_comparisons
#print axioms lower_comparisons
LEAN
}

replay expModel
replay quantizedModel
