module

public import ABG4.FixedRow256Data
public import ABG4.FixedR42Row

@[expose] public section
namespace ABG4.FixedRow256
open ABG4.FixedR42Row ABG4.FixedR42RowCache

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

theorem input8 : ∀ c ∈ chunk8, DataGuard c := by decide +kernel
theorem geometry8 : ∀ c ∈ chunk8, GeometryGuard c := by decide +kernel
theorem verified8 : ∀ c ∈ chunk8, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input8 c h, geometry8 c h⟩

theorem input9 : ∀ c ∈ chunk9, DataGuard c := by decide +kernel
theorem geometry9 : ∀ c ∈ chunk9, GeometryGuard c := by decide +kernel
theorem verified9 : ∀ c ∈ chunk9, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input9 c h, geometry9 c h⟩

theorem input10 : ∀ c ∈ chunk10, DataGuard c := by decide +kernel
theorem geometry10 : ∀ c ∈ chunk10, GeometryGuard c := by decide +kernel
theorem verified10 : ∀ c ∈ chunk10, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input10 c h, geometry10 c h⟩

theorem input11 : ∀ c ∈ chunk11, DataGuard c := by decide +kernel
theorem geometry11 : ∀ c ∈ chunk11, GeometryGuard c := by decide +kernel
theorem verified11 : ∀ c ∈ chunk11, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input11 c h, geometry11 c h⟩

theorem input12 : ∀ c ∈ chunk12, DataGuard c := by decide +kernel
theorem geometry12 : ∀ c ∈ chunk12, GeometryGuard c := by decide +kernel
theorem verified12 : ∀ c ∈ chunk12, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input12 c h, geometry12 c h⟩

theorem input13 : ∀ c ∈ chunk13, DataGuard c := by decide +kernel
theorem geometry13 : ∀ c ∈ chunk13, GeometryGuard c := by decide +kernel
theorem verified13 : ∀ c ∈ chunk13, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input13 c h, geometry13 c h⟩

theorem input14 : ∀ c ∈ chunk14, DataGuard c := by decide +kernel
theorem geometry14 : ∀ c ∈ chunk14, GeometryGuard c := by decide +kernel
theorem verified14 : ∀ c ∈ chunk14, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input14 c h, geometry14 c h⟩

theorem input15 : ∀ c ∈ chunk15, DataGuard c := by decide +kernel
theorem geometry15 : ∀ c ∈ chunk15, GeometryGuard c := by decide +kernel
theorem verified15 : ∀ c ∈ chunk15, DataGuard c ∧ GeometryGuard c :=
  fun c h => ⟨input15 c h, geometry15 c h⟩

end ABG4.FixedRow256
