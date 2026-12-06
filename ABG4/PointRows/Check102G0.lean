module

public import ABG4.PointRows.Data102

@[expose] public section
namespace ABG4.R42PointRows.Row102

open ABG4.FixedR42Row

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem point0 : ∀ s ∈ chunk0, FastPoint s := by decide +kernel
theorem data0 : ∀ s ∈ chunk0, DataGuard s.input := by decide +kernel

theorem point1 : ∀ s ∈ chunk1, FastPoint s := by decide +kernel
theorem data1 : ∀ s ∈ chunk1, DataGuard s.input := by decide +kernel

theorem point2 : ∀ s ∈ chunk2, FastPoint s := by decide +kernel
theorem data2 : ∀ s ∈ chunk2, DataGuard s.input := by decide +kernel

theorem point3 : ∀ s ∈ chunk3, FastPoint s := by decide +kernel
theorem data3 : ∀ s ∈ chunk3, DataGuard s.input := by decide +kernel

theorem point4 : ∀ s ∈ chunk4, FastPoint s := by decide +kernel
theorem data4 : ∀ s ∈ chunk4, DataGuard s.input := by decide +kernel

theorem point5 : ∀ s ∈ chunk5, FastPoint s := by decide +kernel
theorem data5 : ∀ s ∈ chunk5, DataGuard s.input := by decide +kernel

theorem point6 : ∀ s ∈ chunk6, FastPoint s := by decide +kernel
theorem data6 : ∀ s ∈ chunk6, DataGuard s.input := by decide +kernel

theorem point7 : ∀ s ∈ chunk7, FastPoint s := by decide +kernel
theorem data7 : ∀ s ∈ chunk7, DataGuard s.input := by decide +kernel

end ABG4.R42PointRows.Row102
