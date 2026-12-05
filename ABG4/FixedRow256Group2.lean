module

public import ABG4.FixedRow256Data
public import ABG4.FixedR42Row

@[expose] public section
namespace ABG4.FixedRow256
open ABG4.FixedR42Row ABG4.FixedR42RowCache

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

theorem input16 : ∀ c ∈ chunk16, DataGuard c := by decide +kernel
theorem geometry16 : ∀ c ∈ chunk16, GeometryGuard c := by decide +kernel
theorem verified16 : ∀ c ∈ chunk16, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input16 c h, geometry16 c h⟩

theorem input17 : ∀ c ∈ chunk17, DataGuard c := by decide +kernel
theorem geometry17 : ∀ c ∈ chunk17, GeometryGuard c := by decide +kernel
theorem verified17 : ∀ c ∈ chunk17, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input17 c h, geometry17 c h⟩

theorem input18 : ∀ c ∈ chunk18, DataGuard c := by decide +kernel
theorem geometry18 : ∀ c ∈ chunk18, GeometryGuard c := by decide +kernel
theorem verified18 : ∀ c ∈ chunk18, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input18 c h, geometry18 c h⟩

theorem input19 : ∀ c ∈ chunk19, DataGuard c := by decide +kernel
theorem geometry19 : ∀ c ∈ chunk19, GeometryGuard c := by decide +kernel
theorem verified19 : ∀ c ∈ chunk19, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input19 c h, geometry19 c h⟩

theorem input20 : ∀ c ∈ chunk20, DataGuard c := by decide +kernel
theorem geometry20 : ∀ c ∈ chunk20, GeometryGuard c := by decide +kernel
theorem verified20 : ∀ c ∈ chunk20, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input20 c h, geometry20 c h⟩

theorem input21 : ∀ c ∈ chunk21, DataGuard c := by decide +kernel
theorem geometry21 : ∀ c ∈ chunk21, GeometryGuard c := by decide +kernel
theorem verified21 : ∀ c ∈ chunk21, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input21 c h, geometry21 c h⟩

theorem input22 : ∀ c ∈ chunk22, DataGuard c := by decide +kernel
theorem geometry22 : ∀ c ∈ chunk22, GeometryGuard c := by decide +kernel
theorem verified22 : ∀ c ∈ chunk22, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input22 c h, geometry22 c h⟩

theorem input23 : ∀ c ∈ chunk23, DataGuard c := by decide +kernel
theorem geometry23 : ∀ c ∈ chunk23, GeometryGuard c := by decide +kernel
theorem verified23 : ∀ c ∈ chunk23, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input23 c h, geometry23 c h⟩

end ABG4.FixedRow256
