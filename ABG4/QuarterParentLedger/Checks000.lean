module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem index0 : table.indexRow 0 := by decide +kernel
theorem edge0 : table.edgeRow 0 := by decide +kernel
theorem fourth0 : table.fourthRow 0 ≤ fourthNumerator 0 := by decide +kernel
theorem index1 : table.indexRow 1 := by decide +kernel
theorem edge1 : table.edgeRow 1 := by decide +kernel
theorem fourth1 : table.fourthRow 1 ≤ fourthNumerator 1 := by decide +kernel
theorem index2 : table.indexRow 2 := by decide +kernel
theorem edge2 : table.edgeRow 2 := by decide +kernel
theorem fourth2 : table.fourthRow 2 ≤ fourthNumerator 2 := by decide +kernel
theorem index3 : table.indexRow 3 := by decide +kernel
theorem edge3 : table.edgeRow 3 := by decide +kernel
theorem fourth3 : table.fourthRow 3 ≤ fourthNumerator 3 := by decide +kernel
theorem index4 : table.indexRow 4 := by decide +kernel
theorem edge4 : table.edgeRow 4 := by decide +kernel
theorem fourth4 : table.fourthRow 4 ≤ fourthNumerator 4 := by decide +kernel
theorem index5 : table.indexRow 5 := by decide +kernel
theorem edge5 : table.edgeRow 5 := by decide +kernel
theorem fourth5 : table.fourthRow 5 ≤ fourthNumerator 5 := by decide +kernel
theorem index6 : table.indexRow 6 := by decide +kernel
theorem edge6 : table.edgeRow 6 := by decide +kernel
theorem fourth6 : table.fourthRow 6 ≤ fourthNumerator 6 := by decide +kernel
theorem index7 : table.indexRow 7 := by decide +kernel
theorem edge7 : table.edgeRow 7 := by decide +kernel
theorem fourth7 : table.fourthRow 7 ≤ fourthNumerator 7 := by decide +kernel
theorem index8 : table.indexRow 8 := by decide +kernel
theorem edge8 : table.edgeRow 8 := by decide +kernel
theorem fourth8 : table.fourthRow 8 ≤ fourthNumerator 8 := by decide +kernel
theorem index9 : table.indexRow 9 := by decide +kernel
theorem edge9 : table.edgeRow 9 := by decide +kernel
theorem fourth9 : table.fourthRow 9 ≤ fourthNumerator 9 := by decide +kernel
theorem index10 : table.indexRow 10 := by decide +kernel
theorem edge10 : table.edgeRow 10 := by decide +kernel
theorem fourth10 : table.fourthRow 10 ≤ fourthNumerator 10 := by decide +kernel
theorem index11 : table.indexRow 11 := by decide +kernel
theorem edge11 : table.edgeRow 11 := by decide +kernel
theorem fourth11 : table.fourthRow 11 ≤ fourthNumerator 11 := by decide +kernel
theorem index12 : table.indexRow 12 := by decide +kernel
theorem edge12 : table.edgeRow 12 := by decide +kernel
theorem fourth12 : table.fourthRow 12 ≤ fourthNumerator 12 := by decide +kernel
theorem index13 : table.indexRow 13 := by decide +kernel
theorem edge13 : table.edgeRow 13 := by decide +kernel
theorem fourth13 : table.fourthRow 13 ≤ fourthNumerator 13 := by decide +kernel
theorem index14 : table.indexRow 14 := by decide +kernel
theorem edge14 : table.edgeRow 14 := by decide +kernel
theorem fourth14 : table.fourthRow 14 ≤ fourthNumerator 14 := by decide +kernel
theorem index15 : table.indexRow 15 := by decide +kernel
theorem edge15 : table.edgeRow 15 := by decide +kernel
theorem fourth15 : table.fourthRow 15 ≤ fourthNumerator 15 := by decide +kernel

end ABG4.QuarterParentLedger
