module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem edge80 : table.edgeRow 80 := by decide +kernel
theorem fourth80 : table.fourthRow 80 ≤ fourthNumerator 80 := by decide +kernel
theorem edge81 : table.edgeRow 81 := by decide +kernel
theorem fourth81 : table.fourthRow 81 ≤ fourthNumerator 81 := by decide +kernel
theorem edge82 : table.edgeRow 82 := by decide +kernel
theorem fourth82 : table.fourthRow 82 ≤ fourthNumerator 82 := by decide +kernel
theorem edge83 : table.edgeRow 83 := by decide +kernel
theorem fourth83 : table.fourthRow 83 ≤ fourthNumerator 83 := by decide +kernel
theorem edge84 : table.edgeRow 84 := by decide +kernel
theorem fourth84 : table.fourthRow 84 ≤ fourthNumerator 84 := by decide +kernel
theorem edge85 : table.edgeRow 85 := by decide +kernel
theorem fourth85 : table.fourthRow 85 ≤ fourthNumerator 85 := by decide +kernel
theorem edge86 : table.edgeRow 86 := by decide +kernel
theorem fourth86 : table.fourthRow 86 ≤ fourthNumerator 86 := by decide +kernel
theorem edge87 : table.edgeRow 87 := by decide +kernel
theorem fourth87 : table.fourthRow 87 ≤ fourthNumerator 87 := by decide +kernel
theorem edge88 : table.edgeRow 88 := by decide +kernel
theorem fourth88 : table.fourthRow 88 ≤ fourthNumerator 88 := by decide +kernel
theorem edge89 : table.edgeRow 89 := by decide +kernel
theorem fourth89 : table.fourthRow 89 ≤ fourthNumerator 89 := by decide +kernel
theorem edge90 : table.edgeRow 90 := by decide +kernel
theorem fourth90 : table.fourthRow 90 ≤ fourthNumerator 90 := by decide +kernel
theorem edge91 : table.edgeRow 91 := by decide +kernel
theorem fourth91 : table.fourthRow 91 ≤ fourthNumerator 91 := by decide +kernel
theorem edge92 : table.edgeRow 92 := by decide +kernel
theorem fourth92 : table.fourthRow 92 ≤ fourthNumerator 92 := by decide +kernel
theorem edge93 : table.edgeRow 93 := by decide +kernel
theorem fourth93 : table.fourthRow 93 ≤ fourthNumerator 93 := by decide +kernel
theorem edge94 : table.edgeRow 94 := by decide +kernel
theorem fourth94 : table.fourthRow 94 ≤ fourthNumerator 94 := by decide +kernel
theorem edge95 : table.edgeRow 95 := by decide +kernel
theorem fourth95 : table.fourthRow 95 ≤ fourthNumerator 95 := by decide +kernel

end ABG4.QuarterParentLedger
