module

public import ABG4.PointRows.Data122

@[expose] public section
namespace ABG4.R42PointRows.Row122

open ABG4.FixedR42Row

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem point8 : ∀ s ∈ chunk8, FastPoint s := by decide +kernel
theorem data8 : ∀ s ∈ chunk8, DataGuard s.input := by decide +kernel

theorem point9 : ∀ s ∈ chunk9, FastPoint s := by decide +kernel
theorem data9 : ∀ s ∈ chunk9, DataGuard s.input := by decide +kernel

theorem point10 : ∀ s ∈ chunk10, FastPoint s := by decide +kernel
theorem data10 : ∀ s ∈ chunk10, DataGuard s.input := by decide +kernel

theorem point11 : ∀ s ∈ chunk11, FastPoint s := by decide +kernel
theorem data11 : ∀ s ∈ chunk11, DataGuard s.input := by decide +kernel

theorem point12 : ∀ s ∈ chunk12, FastPoint s := by decide +kernel
theorem data12 : ∀ s ∈ chunk12, DataGuard s.input := by decide +kernel

theorem point13 : ∀ s ∈ chunk13, FastPoint s := by decide +kernel
theorem data13 : ∀ s ∈ chunk13, DataGuard s.input := by decide +kernel

theorem point14 : ∀ s ∈ chunk14, FastPoint s := by decide +kernel
theorem data14 : ∀ s ∈ chunk14, DataGuard s.input := by decide +kernel

theorem point15 : ∀ s ∈ chunk15, FastPoint s := by decide +kernel
theorem data15 : ∀ s ∈ chunk15, DataGuard s.input := by decide +kernel

end ABG4.R42PointRows.Row122
