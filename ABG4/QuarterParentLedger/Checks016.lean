module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem index16 : table.indexRow 16 := by decide +kernel
theorem edge16 : table.edgeRow 16 := by decide +kernel
theorem fourth16 : table.fourthRow 16 ≤ fourthNumerator 16 := by decide +kernel
theorem index17 : table.indexRow 17 := by decide +kernel
theorem edge17 : table.edgeRow 17 := by decide +kernel
theorem fourth17 : table.fourthRow 17 ≤ fourthNumerator 17 := by decide +kernel
theorem index18 : table.indexRow 18 := by decide +kernel
theorem edge18 : table.edgeRow 18 := by decide +kernel
theorem fourth18 : table.fourthRow 18 ≤ fourthNumerator 18 := by decide +kernel
theorem index19 : table.indexRow 19 := by decide +kernel
theorem edge19 : table.edgeRow 19 := by decide +kernel
theorem fourth19 : table.fourthRow 19 ≤ fourthNumerator 19 := by decide +kernel
theorem index20 : table.indexRow 20 := by decide +kernel
theorem edge20 : table.edgeRow 20 := by decide +kernel
theorem fourth20 : table.fourthRow 20 ≤ fourthNumerator 20 := by decide +kernel
theorem index21 : table.indexRow 21 := by decide +kernel
theorem edge21 : table.edgeRow 21 := by decide +kernel
theorem fourth21 : table.fourthRow 21 ≤ fourthNumerator 21 := by decide +kernel
theorem index22 : table.indexRow 22 := by decide +kernel
theorem edge22 : table.edgeRow 22 := by decide +kernel
theorem fourth22 : table.fourthRow 22 ≤ fourthNumerator 22 := by decide +kernel
theorem index23 : table.indexRow 23 := by decide +kernel
theorem edge23 : table.edgeRow 23 := by decide +kernel
theorem fourth23 : table.fourthRow 23 ≤ fourthNumerator 23 := by decide +kernel
theorem index24 : table.indexRow 24 := by decide +kernel
theorem edge24 : table.edgeRow 24 := by decide +kernel
theorem fourth24 : table.fourthRow 24 ≤ fourthNumerator 24 := by decide +kernel
theorem index25 : table.indexRow 25 := by decide +kernel
theorem edge25 : table.edgeRow 25 := by decide +kernel
theorem fourth25 : table.fourthRow 25 ≤ fourthNumerator 25 := by decide +kernel
theorem index26 : table.indexRow 26 := by decide +kernel
theorem edge26 : table.edgeRow 26 := by decide +kernel
theorem fourth26 : table.fourthRow 26 ≤ fourthNumerator 26 := by decide +kernel
theorem index27 : table.indexRow 27 := by decide +kernel
theorem edge27 : table.edgeRow 27 := by decide +kernel
theorem fourth27 : table.fourthRow 27 ≤ fourthNumerator 27 := by decide +kernel
theorem index28 : table.indexRow 28 := by decide +kernel
theorem edge28 : table.edgeRow 28 := by decide +kernel
theorem fourth28 : table.fourthRow 28 ≤ fourthNumerator 28 := by decide +kernel
theorem index29 : table.indexRow 29 := by decide +kernel
theorem edge29 : table.edgeRow 29 := by decide +kernel
theorem fourth29 : table.fourthRow 29 ≤ fourthNumerator 29 := by decide +kernel
theorem index30 : table.indexRow 30 := by decide +kernel
theorem edge30 : table.edgeRow 30 := by decide +kernel
theorem fourth30 : table.fourthRow 30 ≤ fourthNumerator 30 := by decide +kernel
theorem index31 : table.indexRow 31 := by decide +kernel
theorem edge31 : table.edgeRow 31 := by decide +kernel
theorem fourth31 : table.fourthRow 31 ≤ fourthNumerator 31 := by decide +kernel

end ABG4.QuarterParentLedger
