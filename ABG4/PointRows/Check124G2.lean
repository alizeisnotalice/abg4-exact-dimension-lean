module

public import ABG4.PointRows.Data124

@[expose] public section
namespace ABG4.R42PointRows.Row124

open ABG4.FixedR42Row

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem point16 : ∀ s ∈ chunk16, FastPoint s := by decide +kernel
theorem data16 : ∀ s ∈ chunk16, DataGuard s.input := by decide +kernel

theorem point17 : ∀ s ∈ chunk17, FastPoint s := by decide +kernel
theorem data17 : ∀ s ∈ chunk17, DataGuard s.input := by decide +kernel

theorem point18 : ∀ s ∈ chunk18, FastPoint s := by decide +kernel
theorem data18 : ∀ s ∈ chunk18, DataGuard s.input := by decide +kernel

theorem point19 : ∀ s ∈ chunk19, FastPoint s := by decide +kernel
theorem data19 : ∀ s ∈ chunk19, DataGuard s.input := by decide +kernel

theorem point20 : ∀ s ∈ chunk20, FastPoint s := by decide +kernel
theorem data20 : ∀ s ∈ chunk20, DataGuard s.input := by decide +kernel

theorem point21 : ∀ s ∈ chunk21, FastPoint s := by decide +kernel
theorem data21 : ∀ s ∈ chunk21, DataGuard s.input := by decide +kernel

theorem point22 : ∀ s ∈ chunk22, FastPoint s := by decide +kernel
theorem data22 : ∀ s ∈ chunk22, DataGuard s.input := by decide +kernel

theorem point23 : ∀ s ∈ chunk23, FastPoint s := by decide +kernel
theorem data23 : ∀ s ∈ chunk23, DataGuard s.input := by decide +kernel

end ABG4.R42PointRows.Row124
