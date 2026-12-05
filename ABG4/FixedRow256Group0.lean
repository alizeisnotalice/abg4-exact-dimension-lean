module

public import ABG4.FixedRow256Data
public import ABG4.FixedR42Row

@[expose] public section
namespace ABG4.FixedRow256
open ABG4.FixedR42Row ABG4.FixedR42RowCache

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

theorem input0 : ∀ c ∈ chunk0, DataGuard c := by decide +kernel
theorem geometry0 : ∀ c ∈ chunk0, GeometryGuard c := by decide +kernel
theorem verified0 : ∀ c ∈ chunk0, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input0 c h, geometry0 c h⟩

theorem input1 : ∀ c ∈ chunk1, DataGuard c := by decide +kernel
theorem geometry1 : ∀ c ∈ chunk1, GeometryGuard c := by decide +kernel
theorem verified1 : ∀ c ∈ chunk1, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input1 c h, geometry1 c h⟩

theorem input2 : ∀ c ∈ chunk2, DataGuard c := by decide +kernel
theorem geometry2 : ∀ c ∈ chunk2, GeometryGuard c := by decide +kernel
theorem verified2 : ∀ c ∈ chunk2, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input2 c h, geometry2 c h⟩

theorem input3 : ∀ c ∈ chunk3, DataGuard c := by decide +kernel
theorem geometry3 : ∀ c ∈ chunk3, GeometryGuard c := by decide +kernel
theorem verified3 : ∀ c ∈ chunk3, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input3 c h, geometry3 c h⟩

theorem input4 : ∀ c ∈ chunk4, DataGuard c := by decide +kernel
theorem geometry4 : ∀ c ∈ chunk4, GeometryGuard c := by decide +kernel
theorem verified4 : ∀ c ∈ chunk4, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input4 c h, geometry4 c h⟩

theorem input5 : ∀ c ∈ chunk5, DataGuard c := by decide +kernel
theorem geometry5 : ∀ c ∈ chunk5, GeometryGuard c := by decide +kernel
theorem verified5 : ∀ c ∈ chunk5, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input5 c h, geometry5 c h⟩

theorem input6 : ∀ c ∈ chunk6, DataGuard c := by decide +kernel
theorem geometry6 : ∀ c ∈ chunk6, GeometryGuard c := by decide +kernel
theorem verified6 : ∀ c ∈ chunk6, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input6 c h, geometry6 c h⟩

theorem input7 : ∀ c ∈ chunk7, DataGuard c := by decide +kernel
theorem geometry7 : ∀ c ∈ chunk7, GeometryGuard c := by decide +kernel
theorem verified7 : ∀ c ∈ chunk7, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input7 c h, geometry7 c h⟩

end ABG4.FixedRow256
