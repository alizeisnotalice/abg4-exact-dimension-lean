module

public import ABG4.FixedRow256Data
public import ABG4.FixedR42Row

@[expose] public section
namespace ABG4.FixedRow256
open ABG4.FixedR42Row ABG4.FixedR42RowCache

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

theorem input24 : ∀ c ∈ chunk24, DataGuard c := by decide +kernel
theorem geometry24 : ∀ c ∈ chunk24, GeometryGuard c := by decide +kernel
theorem verified24 : ∀ c ∈ chunk24, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input24 c h, geometry24 c h⟩

theorem input25 : ∀ c ∈ chunk25, DataGuard c := by decide +kernel
theorem geometry25 : ∀ c ∈ chunk25, GeometryGuard c := by decide +kernel
theorem verified25 : ∀ c ∈ chunk25, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input25 c h, geometry25 c h⟩

theorem input26 : ∀ c ∈ chunk26, DataGuard c := by decide +kernel
theorem geometry26 : ∀ c ∈ chunk26, GeometryGuard c := by decide +kernel
theorem verified26 : ∀ c ∈ chunk26, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input26 c h, geometry26 c h⟩

theorem input27 : ∀ c ∈ chunk27, DataGuard c := by decide +kernel
theorem geometry27 : ∀ c ∈ chunk27, GeometryGuard c := by decide +kernel
theorem verified27 : ∀ c ∈ chunk27, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input27 c h, geometry27 c h⟩

theorem input28 : ∀ c ∈ chunk28, DataGuard c := by decide +kernel
theorem geometry28 : ∀ c ∈ chunk28, GeometryGuard c := by decide +kernel
theorem verified28 : ∀ c ∈ chunk28, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input28 c h, geometry28 c h⟩

theorem input29 : ∀ c ∈ chunk29, DataGuard c := by decide +kernel
theorem geometry29 : ∀ c ∈ chunk29, GeometryGuard c := by decide +kernel
theorem verified29 : ∀ c ∈ chunk29, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input29 c h, geometry29 c h⟩

theorem input30 : ∀ c ∈ chunk30, DataGuard c := by decide +kernel
theorem geometry30 : ∀ c ∈ chunk30, GeometryGuard c := by decide +kernel
theorem verified30 : ∀ c ∈ chunk30, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input30 c h, geometry30 c h⟩

theorem input31 : ∀ c ∈ chunk31, DataGuard c := by decide +kernel
theorem geometry31 : ∀ c ∈ chunk31, GeometryGuard c := by decide +kernel
theorem verified31 : ∀ c ∈ chunk31, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input31 c h, geometry31 c h⟩

end ABG4.FixedRow256
