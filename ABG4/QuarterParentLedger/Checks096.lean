module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem edge96 : table.edgeRow 96 := by decide +kernel
theorem fourth96 : table.fourthRow 96 ≤ fourthNumerator 96 := by decide +kernel
theorem edge97 : table.edgeRow 97 := by decide +kernel
theorem fourth97 : table.fourthRow 97 ≤ fourthNumerator 97 := by decide +kernel
theorem edge98 : table.edgeRow 98 := by decide +kernel
theorem fourth98 : table.fourthRow 98 ≤ fourthNumerator 98 := by decide +kernel
theorem edge99 : table.edgeRow 99 := by decide +kernel
theorem fourth99 : table.fourthRow 99 ≤ fourthNumerator 99 := by decide +kernel
theorem edge100 : table.edgeRow 100 := by decide +kernel
theorem fourth100 : table.fourthRow 100 ≤ fourthNumerator 100 := by decide +kernel
theorem edge101 : table.edgeRow 101 := by decide +kernel
theorem fourth101 : table.fourthRow 101 ≤ fourthNumerator 101 := by decide +kernel
theorem edge102 : table.edgeRow 102 := by decide +kernel
theorem fourth102 : table.fourthRow 102 ≤ fourthNumerator 102 := by decide +kernel
theorem edge103 : table.edgeRow 103 := by decide +kernel
theorem fourth103 : table.fourthRow 103 ≤ fourthNumerator 103 := by decide +kernel
theorem edge104 : table.edgeRow 104 := by decide +kernel
theorem fourth104 : table.fourthRow 104 ≤ fourthNumerator 104 := by decide +kernel
theorem edge105 : table.edgeRow 105 := by decide +kernel
theorem fourth105 : table.fourthRow 105 ≤ fourthNumerator 105 := by decide +kernel
theorem edge106 : table.edgeRow 106 := by decide +kernel
theorem fourth106 : table.fourthRow 106 ≤ fourthNumerator 106 := by decide +kernel
theorem edge107 : table.edgeRow 107 := by decide +kernel
theorem fourth107 : table.fourthRow 107 ≤ fourthNumerator 107 := by decide +kernel
theorem edge108 : table.edgeRow 108 := by decide +kernel
theorem fourth108 : table.fourthRow 108 ≤ fourthNumerator 108 := by decide +kernel
theorem edge109 : table.edgeRow 109 := by decide +kernel
theorem fourth109 : table.fourthRow 109 ≤ fourthNumerator 109 := by decide +kernel
theorem edge110 : table.edgeRow 110 := by decide +kernel
theorem fourth110 : table.fourthRow 110 ≤ fourthNumerator 110 := by decide +kernel
theorem edge111 : table.edgeRow 111 := by decide +kernel
theorem fourth111 : table.fourthRow 111 ≤ fourthNumerator 111 := by decide +kernel

end ABG4.QuarterParentLedger
