module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem edge112 : table.edgeRow 112 := by decide +kernel
theorem fourth112 : table.fourthRow 112 ≤ fourthNumerator 112 := by decide +kernel
theorem edge113 : table.edgeRow 113 := by decide +kernel
theorem fourth113 : table.fourthRow 113 ≤ fourthNumerator 113 := by decide +kernel
theorem edge114 : table.edgeRow 114 := by decide +kernel
theorem fourth114 : table.fourthRow 114 ≤ fourthNumerator 114 := by decide +kernel
theorem edge115 : table.edgeRow 115 := by decide +kernel
theorem fourth115 : table.fourthRow 115 ≤ fourthNumerator 115 := by decide +kernel
theorem edge116 : table.edgeRow 116 := by decide +kernel
theorem fourth116 : table.fourthRow 116 ≤ fourthNumerator 116 := by decide +kernel
theorem edge117 : table.edgeRow 117 := by decide +kernel
theorem fourth117 : table.fourthRow 117 ≤ fourthNumerator 117 := by decide +kernel
theorem edge118 : table.edgeRow 118 := by decide +kernel
theorem fourth118 : table.fourthRow 118 ≤ fourthNumerator 118 := by decide +kernel
theorem edge119 : table.edgeRow 119 := by decide +kernel
theorem fourth119 : table.fourthRow 119 ≤ fourthNumerator 119 := by decide +kernel
theorem edge120 : table.edgeRow 120 := by decide +kernel
theorem fourth120 : table.fourthRow 120 ≤ fourthNumerator 120 := by decide +kernel
theorem edge121 : table.edgeRow 121 := by decide +kernel
theorem fourth121 : table.fourthRow 121 ≤ fourthNumerator 121 := by decide +kernel
theorem edge122 : table.edgeRow 122 := by decide +kernel
theorem fourth122 : table.fourthRow 122 ≤ fourthNumerator 122 := by decide +kernel
theorem edge123 : table.edgeRow 123 := by decide +kernel
theorem fourth123 : table.fourthRow 123 ≤ fourthNumerator 123 := by decide +kernel
theorem edge124 : table.edgeRow 124 := by decide +kernel
theorem fourth124 : table.fourthRow 124 ≤ fourthNumerator 124 := by decide +kernel
theorem edge125 : table.edgeRow 125 := by decide +kernel
theorem fourth125 : table.fourthRow 125 ≤ fourthNumerator 125 := by decide +kernel
theorem edge126 : table.edgeRow 126 := by decide +kernel
theorem fourth126 : table.fourthRow 126 ≤ fourthNumerator 126 := by decide +kernel
theorem edge127 : table.edgeRow 127 := by decide +kernel
theorem fourth127 : table.fourthRow 127 ≤ fourthNumerator 127 := by decide +kernel

end ABG4.QuarterParentLedger
