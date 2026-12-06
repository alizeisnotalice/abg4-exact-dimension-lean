module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem edge64 : table.edgeRow 64 := by decide +kernel
theorem fourth64 : table.fourthRow 64 ≤ fourthNumerator 64 := by decide +kernel
theorem edge65 : table.edgeRow 65 := by decide +kernel
theorem fourth65 : table.fourthRow 65 ≤ fourthNumerator 65 := by decide +kernel
theorem edge66 : table.edgeRow 66 := by decide +kernel
theorem fourth66 : table.fourthRow 66 ≤ fourthNumerator 66 := by decide +kernel
theorem edge67 : table.edgeRow 67 := by decide +kernel
theorem fourth67 : table.fourthRow 67 ≤ fourthNumerator 67 := by decide +kernel
theorem edge68 : table.edgeRow 68 := by decide +kernel
theorem fourth68 : table.fourthRow 68 ≤ fourthNumerator 68 := by decide +kernel
theorem edge69 : table.edgeRow 69 := by decide +kernel
theorem fourth69 : table.fourthRow 69 ≤ fourthNumerator 69 := by decide +kernel
theorem edge70 : table.edgeRow 70 := by decide +kernel
theorem fourth70 : table.fourthRow 70 ≤ fourthNumerator 70 := by decide +kernel
theorem edge71 : table.edgeRow 71 := by decide +kernel
theorem fourth71 : table.fourthRow 71 ≤ fourthNumerator 71 := by decide +kernel
theorem edge72 : table.edgeRow 72 := by decide +kernel
theorem fourth72 : table.fourthRow 72 ≤ fourthNumerator 72 := by decide +kernel
theorem edge73 : table.edgeRow 73 := by decide +kernel
theorem fourth73 : table.fourthRow 73 ≤ fourthNumerator 73 := by decide +kernel
theorem edge74 : table.edgeRow 74 := by decide +kernel
theorem fourth74 : table.fourthRow 74 ≤ fourthNumerator 74 := by decide +kernel
theorem edge75 : table.edgeRow 75 := by decide +kernel
theorem fourth75 : table.fourthRow 75 ≤ fourthNumerator 75 := by decide +kernel
theorem edge76 : table.edgeRow 76 := by decide +kernel
theorem fourth76 : table.fourthRow 76 ≤ fourthNumerator 76 := by decide +kernel
theorem edge77 : table.edgeRow 77 := by decide +kernel
theorem fourth77 : table.fourthRow 77 ≤ fourthNumerator 77 := by decide +kernel
theorem edge78 : table.edgeRow 78 := by decide +kernel
theorem fourth78 : table.fourthRow 78 ≤ fourthNumerator 78 := by decide +kernel
theorem edge79 : table.edgeRow 79 := by decide +kernel
theorem fourth79 : table.fourthRow 79 ≤ fourthNumerator 79 := by decide +kernel

end ABG4.QuarterParentLedger
