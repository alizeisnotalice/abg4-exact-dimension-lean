module

public import ABG4.R42QuarterSlope

@[expose] public section
namespace ABG4.R42QuarterParent

open Finset
open ABG4.Periodic ABG4.FixedR42Parent ABG4.R42QuarterSlope
open scoped BigOperators

noncomputable section

set_option maxRecDepth 4096

abbrev ParentIndex := ℕ × ℕ

def reflectIndex (p : ParentIndex) : ParentIndex := (127-p.1,127-p.2)

/-- One triangular orbit representative, including both diagonal seams. -/
def Canonical (p : ParentIndex) : Prop := p.1 ≤ p.2 ∧ p.1+p.2 ≤ 127

instance (p : ParentIndex) : Decidable (Canonical p) := by unfold Canonical; infer_instance

def foldMirror (p : ParentIndex) : ParentIndex :=
  if p.1+p.2 ≤ 127 then p else reflectIndex p

def foldSwap (p : ParentIndex) : ParentIndex :=
  if p.1 ≤ p.2 then p else p.swap

def representative (p : ParentIndex) : ParentIndex := foldSwap (foldMirror p)

def transformPhase (p : ParentIndex) (q : Phase) : Phase :=
  let y := if p.1+p.2 ≤ 127 then q else mirrorPhase q
  if (foldMirror p).1 ≤ (foldMirror p).2 then y else swapPhase y

def repSwapped (p : ParentIndex) : Prop := (foldMirror p).2 < (foldMirror p).1

instance (p : ParentIndex) : Decidable (repSwapped p) := by unfold repSwapped; infer_instance

theorem canonical_indices {p : ParentIndex} (h : Canonical p) : p.1 < 64 ∧ p.2 < 128 := by
  obtain ⟨h₁,h₂⟩ := h
  omega

theorem representative_canonical {p : ParentIndex} (h₁ : p.1 < 128) (h₂ : p.2 < 128) :
    Canonical (representative p) := by
  rcases p with ⟨i,j⟩
  change i < 128 at h₁
  change j < 128 at h₂
  by_cases h : i+j ≤ 127
  · by_cases hs : i ≤ j
    · simpa [representative,foldSwap,foldMirror,h,hs] using
        (show Canonical (i,j) from ⟨hs,h⟩)
    · simpa [representative,foldSwap,foldMirror,h,hs,Prod.swap] using
        (show Canonical (j,i) from ⟨by omega,by omega⟩)
  · by_cases hs : 127-i ≤ 127-j
    · simpa [representative,foldSwap,foldMirror,h,hs,reflectIndex] using
        (show Canonical (127-i,127-j) from ⟨hs,by dsimp; omega⟩)
    · simpa [representative,foldSwap,foldMirror,h,hs,reflectIndex,Prod.swap] using
        (show Canonical (127-j,127-i) from ⟨by dsimp; omega,by dsimp; omega⟩)

@[simp] theorem representative_of_canonical {p : ParentIndex} (h : Canonical p) :
    representative p = p := by
  simp [representative,foldSwap,foldMirror,h.1,h.2]

theorem representative_swap (p : ParentIndex) : representative p.swap = representative p := by
  rcases p with ⟨i,j⟩
  have hsum : (j+i ≤ 127) ↔ i+j ≤ 127 := by omega
  change representative (j,i) = representative (i,j)
  simp only [representative,foldMirror,foldSwap,reflectIndex,Prod.fst,Prod.snd,hsum]
  split
  · split <;> split <;> simp_all only [Prod.swap,Prod.mk.injEq] <;> omega
  · split <;> split <;> simp_all only [Prod.swap,Prod.mk.injEq] <;> omega

theorem reflectIndex_involutive {p : ParentIndex} (h₁ : p.1 < 128) (h₂ : p.2 < 128) :
    reflectIndex (reflectIndex p) = p := by
  rcases p with ⟨i,j⟩
  simp only [reflectIndex,Prod.mk.injEq,Prod.fst,Prod.snd]
  omega

@[simp] theorem reflectIndex_swap (p : ParentIndex) : reflectIndex p.swap = (reflectIndex p).swap := rfl

theorem representative_reflect {p : ParentIndex} (h₁ : p.1 < 128) (h₂ : p.2 < 128) :
    representative (reflectIndex p) = representative p := by
  have hh : (foldMirror (reflectIndex p)).1+(foldMirror (reflectIndex p)).2 ≤ 127 := by
    unfold foldMirror
    split
    · assumption
    · rw [reflectIndex_involutive h₁ h₂]
      simp only [reflectIndex,Prod.fst,Prod.snd] at *
      omega
  by_cases h : p.1+p.2 < 127
  · have hR : ¬ (reflectIndex p).1+(reflectIndex p).2 ≤ 127 := by
      simp only [reflectIndex,Prod.fst,Prod.snd]
      omega
    simp [representative,foldMirror,show p.1+p.2 ≤ 127 from h.le,hR,
      reflectIndex_involutive h₁ h₂]
  · by_cases hG : 127 < p.1+p.2
    · have hR : (reflectIndex p).1+(reflectIndex p).2 ≤ 127 := by
        simp only [reflectIndex,Prod.fst,Prod.snd]
        omega
      simp [representative,foldMirror,not_le.mpr hG,hR]
    · have he : reflectIndex p = p.swap := by
        rcases p with ⟨i,j⟩
        simp only [reflectIndex,Prod.swap,Prod.mk.injEq] at *
        omega
      rw [he,representative_swap]

def parentGrid : Finset ParentIndex := (range 128).product (range 128)

theorem mem_parentGrid {p : ParentIndex} : p ∈ parentGrid ↔ p.1 < 128 ∧ p.2 < 128 := by
  change p ∈ (range 128).product (range 128) ↔ _
  exact Finset.mem_product.trans (and_congr Finset.mem_range Finset.mem_range)

def quarterParents : Finset ParentIndex := parentGrid.filter Canonical

def parentOrbit (p : ParentIndex) : Finset ParentIndex :=
  {p,p.swap,reflectIndex p,(reflectIndex p).swap}

private theorem parentOrbit_subset_grid {p : ParentIndex} (hp : p ∈ parentGrid) :
    parentOrbit p ⊆ parentGrid := by
  rcases p with ⟨i,j⟩
  rw [mem_parentGrid] at hp
  intro b hb
  simp only [parentOrbit,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [mem_parentGrid,reflectIndex,Prod.swap,Prod.fst,Prod.snd] <;>
    omega

private theorem representative_mem_orbit (p : ParentIndex) : representative p ∈ parentOrbit p := by
  unfold representative foldSwap foldMirror
  split <;> split <;> simp [parentOrbit]

theorem representative_mem_quarterParents {p : ParentIndex} (hp : p ∈ parentGrid) :
    representative p ∈ quarterParents := by
  have h := mem_parentGrid.mp hp
  exact Finset.mem_filter.mpr
    ⟨parentOrbit_subset_grid hp (representative_mem_orbit p), representative_canonical h.1 h.2⟩

private theorem orbit_fiber {p : ParentIndex} (hp : p ∈ quarterParents) :
    parentGrid.filter (fun u => representative u = p) = parentOrbit p := by
  obtain ⟨hpGrid,hCan⟩ := Finset.mem_filter.mp hp
  ext x
  constructor
  · intro hx
    obtain ⟨hGrid,hEq⟩ := Finset.mem_filter.mp hx
    have hBound := mem_parentGrid.mp hGrid
    have hm := reflectIndex_involutive hBound.1 hBound.2
    simp only [parentOrbit,Finset.mem_insert,Finset.mem_singleton]
    unfold representative foldSwap foldMirror at hEq
    split at hEq <;> split at hEq
    · exact .inl hEq
    · exact .inr (.inl (by rw [← hEq]; cases x; rfl))
    · exact .inr (.inr (.inl (by rw [← hEq,hm])))
    · exact .inr (.inr (.inr (by rw [← hEq,reflectIndex_swap,hm]; cases x; rfl)))
  · intro hx
    refine Finset.mem_filter.mpr ⟨parentOrbit_subset_grid hpGrid hx, ?_⟩
    have hBound := mem_parentGrid.mp hpGrid
    simp only [parentOrbit,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact representative_of_canonical hCan
    · rw [representative_swap,representative_of_canonical hCan]
    · rw [representative_reflect hBound.1 hBound.2,representative_of_canonical hCan]
    · rw [representative_swap,representative_reflect hBound.1 hBound.2,representative_of_canonical hCan]

/-- Weighted representative sum over the literal (128^2) grid. The
multiplicity is the cardinal of the actual orbit, including fixed seams. -/
theorem sum_representatives (B : ParentIndex → ℤ) :
    (∑ i ∈ range 128, ∑ j ∈ range 128, B (representative (i,j))) =
    ∑ r ∈ quarterParents, ((parentOrbit r).card : ℤ)*B r := by
  rw [← Finset.sum_product']
  change (∑ p ∈ parentGrid, B (representative p)) = _
  calc
    _ = ∑ r ∈ quarterParents, ∑ p ∈ parentGrid.filter (fun p => representative p = r),
      B (representative p) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp => representative_mem_quarterParents hp) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        _ = ∑ _p ∈ parentGrid.filter (fun p => representative p = r), B r := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by rw [Finset.sum_const,orbit_fiber hr,nsmul_eq_mul]

theorem quarterParents_card : quarterParents.card = 4160 := by
  decide +kernel

theorem transformPhase_G (p : ParentIndex) (q : Phase) (z : ℝ) :
    G (transformPhase p q) z = G q z := by
  unfold transformPhase
  split <;> split <;> simp only [G_swapPhase, G_mirrorPhase]

theorem transformPhase_vertical (p : ParentIndex) (q : Phase) (z : ℝ) :
    vertical (transformPhase p q) z = vertical q z := by
  unfold transformPhase
  split <;> split <;> simp only [vertical_swapPhase,vertical_mirrorPhase]

theorem transformPhase_mem_tile {p : ParentIndex} (h₁ : p.1 < 128) (h₂ : p.2 < 128)
    {q : Phase} (hq : q ∈ parentTile p.1 p.2) :
    transformPhase p q ∈ parentTile (representative p).1 (representative p).2 := by
  by_cases h : p.1+p.2 ≤ 127
  · by_cases hs : p.1 ≤ p.2
    · simpa [transformPhase,representative,foldSwap,foldMirror,h,hs] using hq
    · simpa [transformPhase,representative,foldSwap,foldMirror,h,hs,swapPhase,Prod.swap] using
        (show swapPhase q ∈ parentTile p.2 p.1 from ⟨hq.2,hq.1⟩)
  · have hm : mirrorPhase q ∈ parentTile (127-p.1) (127-p.2) :=
      ⟨mirror_mem_parent_tile h₂ hq.1,mirror_mem_parent_tile h₁ hq.2⟩
    by_cases hs : 127-p.1 ≤ 127-p.2
    · simpa [transformPhase,representative,foldSwap,foldMirror,h,hs,reflectIndex] using hm
    · simpa [transformPhase,representative,foldSwap,foldMirror,h,hs,reflectIndex,Prod.swap] using
        (show swapPhase (mirrorPhase q) ∈ parentTile (127-p.2) (127-p.1) from ⟨hm.2,hm.1⟩)

#print axioms sum_representatives
#print axioms quarterParents_card
#print axioms transformPhase_mem_tile

end

end ABG4.R42QuarterParent
