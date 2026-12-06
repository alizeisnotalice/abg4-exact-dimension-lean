module

public import ABG4.PointRows.Data102

@[expose] public section
namespace ABG4.R42PointRows.Row102

open ABG4.FixedR42Row

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem point24 : ∀ s ∈ chunk24, FastPoint s := by decide +kernel
theorem data24 : ∀ s ∈ chunk24, DataGuard s.input := by decide +kernel

theorem point25 : ∀ s ∈ chunk25, FastPoint s := by decide +kernel
theorem data25 : ∀ s ∈ chunk25, DataGuard s.input := by decide +kernel

theorem point26 : ∀ s ∈ chunk26, FastPoint s := by decide +kernel
theorem data26 : ∀ s ∈ chunk26, DataGuard s.input := by decide +kernel

theorem point27 : ∀ s ∈ chunk27, FastPoint s := by decide +kernel
theorem data27 : ∀ s ∈ chunk27, DataGuard s.input := by decide +kernel

theorem point28 : ∀ s ∈ chunk28, FastPoint s := by decide +kernel
theorem data28 : ∀ s ∈ chunk28, DataGuard s.input := by decide +kernel

theorem point29 : ∀ s ∈ chunk29, FastPoint s := by decide +kernel
theorem data29 : ∀ s ∈ chunk29, DataGuard s.input := by decide +kernel

theorem point30 : ∀ s ∈ chunk30, FastPoint s := by decide +kernel
theorem data30 : ∀ s ∈ chunk30, DataGuard s.input := by decide +kernel

theorem point31 : ∀ s ∈ chunk31, FastPoint s := by decide +kernel
theorem data31 : ∀ s ∈ chunk31, DataGuard s.input := by decide +kernel

end ABG4.R42PointRows.Row102
