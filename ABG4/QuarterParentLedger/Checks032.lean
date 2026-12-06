module

public import ABG4.QuarterParentLedger.Table

@[expose] public section
namespace ABG4.QuarterParentLedger

open ABG4.R42QuarterParent

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem index32 : table.indexRow 32 := by decide +kernel
theorem edge32 : table.edgeRow 32 := by decide +kernel
theorem fourth32 : table.fourthRow 32 ≤ fourthNumerator 32 := by decide +kernel
theorem index33 : table.indexRow 33 := by decide +kernel
theorem edge33 : table.edgeRow 33 := by decide +kernel
theorem fourth33 : table.fourthRow 33 ≤ fourthNumerator 33 := by decide +kernel
theorem index34 : table.indexRow 34 := by decide +kernel
theorem edge34 : table.edgeRow 34 := by decide +kernel
theorem fourth34 : table.fourthRow 34 ≤ fourthNumerator 34 := by decide +kernel
theorem index35 : table.indexRow 35 := by decide +kernel
theorem edge35 : table.edgeRow 35 := by decide +kernel
theorem fourth35 : table.fourthRow 35 ≤ fourthNumerator 35 := by decide +kernel
theorem index36 : table.indexRow 36 := by decide +kernel
theorem edge36 : table.edgeRow 36 := by decide +kernel
theorem fourth36 : table.fourthRow 36 ≤ fourthNumerator 36 := by decide +kernel
theorem index37 : table.indexRow 37 := by decide +kernel
theorem edge37 : table.edgeRow 37 := by decide +kernel
theorem fourth37 : table.fourthRow 37 ≤ fourthNumerator 37 := by decide +kernel
theorem index38 : table.indexRow 38 := by decide +kernel
theorem edge38 : table.edgeRow 38 := by decide +kernel
theorem fourth38 : table.fourthRow 38 ≤ fourthNumerator 38 := by decide +kernel
theorem index39 : table.indexRow 39 := by decide +kernel
theorem edge39 : table.edgeRow 39 := by decide +kernel
theorem fourth39 : table.fourthRow 39 ≤ fourthNumerator 39 := by decide +kernel
theorem index40 : table.indexRow 40 := by decide +kernel
theorem edge40 : table.edgeRow 40 := by decide +kernel
theorem fourth40 : table.fourthRow 40 ≤ fourthNumerator 40 := by decide +kernel
theorem index41 : table.indexRow 41 := by decide +kernel
theorem edge41 : table.edgeRow 41 := by decide +kernel
theorem fourth41 : table.fourthRow 41 ≤ fourthNumerator 41 := by decide +kernel
theorem index42 : table.indexRow 42 := by decide +kernel
theorem edge42 : table.edgeRow 42 := by decide +kernel
theorem fourth42 : table.fourthRow 42 ≤ fourthNumerator 42 := by decide +kernel
theorem index43 : table.indexRow 43 := by decide +kernel
theorem edge43 : table.edgeRow 43 := by decide +kernel
theorem fourth43 : table.fourthRow 43 ≤ fourthNumerator 43 := by decide +kernel
theorem index44 : table.indexRow 44 := by decide +kernel
theorem edge44 : table.edgeRow 44 := by decide +kernel
theorem fourth44 : table.fourthRow 44 ≤ fourthNumerator 44 := by decide +kernel
theorem index45 : table.indexRow 45 := by decide +kernel
theorem edge45 : table.edgeRow 45 := by decide +kernel
theorem fourth45 : table.fourthRow 45 ≤ fourthNumerator 45 := by decide +kernel
theorem index46 : table.indexRow 46 := by decide +kernel
theorem edge46 : table.edgeRow 46 := by decide +kernel
theorem fourth46 : table.fourthRow 46 ≤ fourthNumerator 46 := by decide +kernel
theorem index47 : table.indexRow 47 := by decide +kernel
theorem edge47 : table.edgeRow 47 := by decide +kernel
theorem fourth47 : table.fourthRow 47 ≤ fourthNumerator 47 := by decide +kernel

end ABG4.QuarterParentLedger
