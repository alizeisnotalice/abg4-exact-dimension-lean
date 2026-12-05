module

public import ABG4.R42QuarterParent
public import ABG4.R42FoldedParentPointAttach

@[expose] public section
namespace ABG4.R42QuarterParent

open Set Finset
open ABG4.DyadicInterval ABG4.FixedR42Cell ABG4.FixedR42Inputs ABG4.FixedR42RowCache
  ABG4.FixedR42Parent ABG4.FixedR42EntropyBudget ABG4.MaterializedPhase256 ABG4.Periodic
  ABG4.FixedR42ParentGraph ABG4.FoldedParent ABG4.R42PointRows ABG4.RowReplay
  ABG4.PeriodicTensorPeano4 ABG4.R42FoldedParentPointAttach ABG4.R42MixedQuadrature ABG4.R42FourthQuadrature

open scoped BigOperators ContDiff

noncomputable section

private theorem node_mem_parentTile (i j : ℕ) : center i j ∈ parentTile (i/2) (j/2) := by
  have mid (k : ℕ) : middle radius k ∈ tile radius k := by
    simp only [tile,cut,middle,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [radius_pos]
  rw [center_eq_middle]
  exact ⟨tile_subset_parent _ (mid _),tile_subset_parent _ (mid _)⟩

theorem actual_sum_quarter {i : ℕ} {samples : List Sample} {total : ℤ}
    (h : CheckedRow i samples total) (hi : i < 256) (P : ParentGuards)
    {T : Phase → ℝ} (hT : SelectedGraph P T)
    (hc : ∀ s ∈ samples, let p := actualCandidate P (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi) :
    (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ) ≤ (total : ℝ) := by
  have node (s : Sample) (hs : s ∈ samples) :
      H T (center s.input.cell.i s.input.cell.j) * (denom precision : ℝ) ≤ (upper s : ℝ) := by
    have hm : index s ∈ samples.map index := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [h.indices] at hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have hsi : s.input.cell.i = i := (congrArg Prod.fst he).symm
    have hsj_eq : j = s.input.cell.j := congrArg Prod.snd he
    have hsj : s.input.cell.j < 256 := hsj_eq ▸ List.mem_range.mp hj
    have hI : i/2 < 128 := by omega
    have hJ : s.input.cell.j/2 < 128 := by omega
    have hP : center s.input.cell.i s.input.cell.j ∈ parentTile (i/2) (s.input.cell.j/2) := by
      rw [hsi]
      exact node_mem_parentTile _ _
    have hS := actualSlab P hI hJ
    obtain ⟨hlo,hhi⟩ := hc s hs
    exact (point_sound_in_slab s.input _
      (pointGuard_of_fast s _ (h.data s hs) (h.points s hs) hlo hhi)
      hS hT.zero hP (hT.bracket _ hI _ hJ _ hP)).2
  have hadd (xs : List Sample) (hx : ∀ s ∈ xs, s ∈ samples) :
      (xs.map (fun s => H T (center s.input.cell.i s.input.cell.j))).sum * (denom precision : ℝ) ≤
        ((xs.map upper).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons s ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      exact add_le_add (node s (hx s List.mem_cons_self)) (ih fun t ht => hx t (List.mem_cons_of_mem _ ht))
  have ht := hadd samples (fun _ hs => hs)
  have he : (samples.map fun s => H T (center s.input.cell.i s.input.cell.j)).sum =
      ∑ j ∈ range 256, H T (center i j) := by
    have hl := congrArg (fun xs : List (ℕ × ℕ) => (xs.map fun r => H T (center r.1 r.2)).sum) h.indices
    simp only [List.map_map, Function.comp_def, index] at hl
    have erange (n : ℕ) : (List.range n).toFinset = range n := by
      ext j
      simp
    rw [hl, list_sum_eq_finset _ List.nodup_range, erange]
  rwa [he, h.sum] at ht

/-- Combine the existing exact fine-row budgets after attaching each sample
to the selected graph on its actual reflected parent slab. -/
theorem midpoint_of_quarter_rows {T : Phase → ℝ} (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (hrows : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (hbudget : (∑ i ∈ range 256, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision)
    (P : ParentGuards) (hT : SelectedGraph P T)
    (hc : ∀ i < 256, ∀ s ∈ rows i, let p := actualCandidate P (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 := by
  have hs : (∑ i ∈ range 256, (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ)) ≤
      ∑ i ∈ range 256, (totals i : ℝ) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact actual_sum_quarter (hrows i hi') hi' P hT (hc i hi')
  rw [← sum_mul, ← Int.cast_sum] at hs
  have hR : ((∑ i ∈ range 256, totals i : ℤ) : ℝ)*10^7 ≤
      (-35503 : ℝ)*256^2*(denom precision : ℝ) := by exact_mod_cast hbudget
  simp only [center_eq_middle, ← (show radius = Real.pi/256 from rfl)] at hs
  rw [sum_comm (s := range 256) (t := range 256)] at hs
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 256^2)).2
  apply (mul_le_mul_iff_of_pos_right (denom_real_pos precision)).mp
  nlinarith only [hs,hR]

/-- The full 128² parent geometry and the existing integer midpoint
budget use only one nonlinear parent replay per spatial orbit. -/
theorem periodic_entropy_of_quarter_certificates (P : ParentGuards)
    (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (hr : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (ha : ∀ i < 256, ∀ s ∈ rows i, let p := actualCandidate P (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi)
    (hm : (∑ i ∈ range 256, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision)
    (hf : FourthBudget P) :
    ∃ T : Phase → ℝ, SelectedGraph P T ∧ periodMean T < -(3549/1000000 : ℝ) := by
  obtain ⟨T,hT⟩ := periodic_quarter_parent_graph P
  have hM := midpoint_of_quarter_rows rows totals hr hm P hT ha
  exact ⟨T,hT,entropy_of_quarter_parent_graph hT hM hf⟩

#print axioms actual_sum_quarter
#print axioms midpoint_of_quarter_rows
#print axioms periodic_entropy_of_quarter_certificates

end

end ABG4.R42QuarterParent
