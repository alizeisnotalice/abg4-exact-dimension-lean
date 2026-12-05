module

public import ABG4.R42CatalogAssembly

@[expose] public section

namespace ABG4.R42QuarterSlope

open Set
open Finset (range)
open scoped BigOperators ContDiff
open ABG4.Periodic ABG4.ModalPartialJet ABG4.PeriodicPropagation
  ABG4.R42CatalogAssembly ABG4.FixedR42Parent ABG4.FixedR42ParentGraph
  ABG4.FixedR42Cell ABG4.FixedR42RowCache ABG4.FixedR42Inputs ABG4.FoldedParent
  ABG4.R42PointRows ABG4.RowReplay ABG4.IntegerRectSlabs ABG4.DyadicInterval

noncomputable section

def swapPhase (q : Phase) : Phase := (q.2,q.1)

private def swapMode (k : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ k.2 then (k.2,k.1) else (-k.2,-k.1)

private theorem oriented_swap (k : ℤ × ℤ)
    (hk : 0 < k.1 ∨ k.1 = 0 ∧ 0 < k.2) :
    0 < (swapMode k).1 ∨ (swapMode k).1 = 0 ∧ 0 < (swapMode k).2 := by
  by_cases h : 0 ≤ k.2
  · simp only [swapMode,ite_eq_left h]
    omega
  · simp only [swapMode,ite_eq_right h]
    omega

private theorem mode_swap_swap (k : ℤ × ℤ)
    (hk : 0 < k.1 ∨ k.1 = 0 ∧ 0 < k.2) : swapMode (swapMode k) = k := by
  by_cases h : 0 ≤ k.2
  · have h₁ : 0 ≤ k.1 := by omega
    simp only [swapMode,ite_eq_left h,ite_eq_left h₁,Prod.mk.eta]
  · have h₁ : ¬ 0 ≤ -k.1 := by omega
    simp only [swapMode,ite_eq_right h,ite_eq_right h₁,neg_neg,Prod.mk.eta]

private theorem shell_swapMode (k : ℤ × ℤ) : shellIndex (swapMode k) = shellIndex k := by
  by_cases h : 0 ≤ k.2
  · simp only [swapMode,ite_eq_left h,shellIndex]
    ring
  · simp only [swapMode,ite_eq_right h,shellIndex]
    ring

private theorem mode_phase_swap (k : ℤ × ℤ) (m : ℕ) (q : Phase) (z : ℝ) :
    phaseMode k m (swapPhase q) z = phaseMode (swapMode k) m q z := by
  unfold phaseMode
  congr 1
  by_cases h : 0 ≤ k.2
  · simp only [swapMode,ite_eq_left h,swapPhase]
    rw [add_comm]
  · simp only [swapMode,ite_eq_right h,swapPhase,Int.cast_neg,neg_mul,← neg_add,Real.cos_neg]
    rw [add_comm]

theorem G_swapPhase (q : Phase) (z : ℝ) : G (swapPhase q) z = G q z := by
  unfold G
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hSize : m ≤ 21 := by
    have h : ∀ b ∈ shells, b ≤ 21 := by decide +kernel
    exact h m hm
  have hMem (k : ℤ × ℤ) (hk : k ∈ modes m) : swapMode k ∈ modes m := by
    rw [mem_modes hSize] at hk ⊢
    exact ⟨oriented_swap k hk.1,(shell_swapMode k).trans hk.2⟩
  calc
    _ = ∑ k ∈ modes m, weight m * phaseMode (swapMode k) m q z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mode_phase_swap]
    _ = _ := by
      apply Finset.sum_nbij' swapMode swapMode hMem hMem
      · intro k hk
        exact mode_swap_swap k ((mem_modes hSize k).mp hk).1
      · intro k hk
        exact mode_swap_swap k ((mem_modes hSize k).mp hk).1
      · intro k _
        rfl

theorem vertical_swapPhase (q : Phase) (z : ℝ) :
    vertical (swapPhase q) z = vertical q z := by
  rw [← (vertical_deriv _ _).deriv, ← (vertical_deriv _ _).deriv]
  exact congrArg (fun f : ℝ → ℝ => deriv f z) (funext (G_swapPhase q))

private theorem phaseU_line (x y z : ℝ) :
    HasDerivAt (fun s => G (s,y) z) (phaseU (x,y) z) x := by
  have h := raw_deriv zero (hasDerivAt_id x) (hasDerivAt_const x y) (hasDerivAt_const x z)
  simpa only [raw_zero,id_eq,one_mul,mul_one,mul_zero,add_zero,
    show zero.upU = eU by rfl,(raw_first_coordinates (x,y) z).2.1] using h

private theorem phaseV_line (x y z : ℝ) :
    HasDerivAt (fun s => G (x,s) z) (phaseV (x,y) z) y := by
  have h := raw_deriv zero (hasDerivAt_const y x) (hasDerivAt_id y) (hasDerivAt_const y z)
  simpa only [raw_zero,id_eq,one_mul,mul_one,mul_zero,zero_add,add_zero,
    show zero.upV = eV by rfl,(raw_first_coordinates (x,y) z).2.2] using h

theorem phaseU_swapPhase (q : Phase) (z : ℝ) : phaseU (swapPhase q) z = phaseV q z := by
  rcases q with ⟨x,y⟩
  have e : (fun s : ℝ => G (s,x) z) = fun s => G (x,s) z :=
    funext (fun s => G_swapPhase (x,s) z)
  have h := phaseU_line y x z
  rw [e] at h
  exact h.unique (phaseV_line x y z)

theorem phaseV_swapPhase (q : Phase) (z : ℝ) : phaseV (swapPhase q) z = phaseU q z := by
  simpa only [swapPhase,Prod.fst,Prod.snd,Prod.mk.eta] using (phaseU_swapPhase (swapPhase q) z).symm

theorem slopeSq_swapPhase (q : Phase) (z : ℝ) : slopeSq (swapPhase q) z = slopeSq q z := by
  simp only [slopeSq,vertical_swapPhase,phaseU_swapPhase,phaseV_swapPhase]
  congr 1
  ring

/-- The periodic zero selected by positive-height vertical slabs is the
highest root at every phase, once their certified derivative floor is supplied. -/
theorem selected_root_swap {T : Phase → ℝ} (hc : Continuous T) (hp : PhasePeriodic T)
    (hpos : ∀ q, 0 ≤ T q) (hz : ∀ q, G q (T q) = 0)
    (hV : ∀ q, (1/8 : ℝ) ≤ vertical q (T q)) (q : Phase) :
    T (swapPhase q) = T q := by
  have hmono (p : Phase) : StrictMonoOn (G p) (Ici (T p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (vertical_deriv p t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(vertical_deriv p t).deriv]
    exact (by norm_num : (0 : ℝ) < 1/8).trans_le
      (vertical_one_eighth_above_graph hc hp hpos hV p t (interior_subset ht))
  apply le_antisymm
  · by_contra! h
    have H := hmono q (show T q ∈ Ici (T q) from le_rfl) (show T (swapPhase q) ∈ Ici (T q) from h.le) h
    rw [← G_swapPhase q (T (swapPhase q)), hz, hz] at H
    exact (lt_irrefl _ H)
  · by_contra! h
    have H := hmono (swapPhase q) (show T (swapPhase q) ∈ Ici (T (swapPhase q)) from le_rfl)
      (show T q ∈ Ici (T (swapPhase q)) from h.le) h
    rw [G_swapPhase q (T q), hz, hz] at H
    exact (lt_irrefl _ H)

/-- Closed-tile representatives of the two exact spatial reflections.
Both diagonal seams are included. -/
def canonical (i j : ℕ) : Prop := i ≤ j ∧ i+j ≤ 1023

instance (i j : ℕ) : Decidable (canonical i j) := by unfold canonical; infer_instance

structure QuarterCover (K : Catalog) where
  level (i j : ℕ) : canonical i j → Fin 3
  leaf (i j : ℕ) (h : canonical i j) :
    SlopeLeaf (factor (level i j h)) (i / factor (level i j h)) (j / factor (level i j h))
  overlap (i j : ℕ) (h : canonical i j) :
    let p := candidate K (i/8) (j/8)
    max p.cell.lo (leaf i j h).lo ≤ min p.cell.hi (leaf i j h).hi

theorem canonical_indices {i j : ℕ} (h : canonical i j) : i < 512 ∧ j < 1024 := by
  rcases h with ⟨hle,hadd⟩
  omega

theorem canonical_adaptive_indices {i j : ℕ} (h : canonical i j) (k : Fin 3) :
    i/factor k ≤ j/factor k ∧ i/factor k+j/factor k ≤ 1024/factor k-1 := by
  rcases h with ⟨hle,hadd⟩
  fin_cases k <;> norm_num [factor] <;> omega

private theorem source_slope (K : Catalog) (S : QuarterCover K)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0) (ht : FoldedHeight K T)
    {i j : ℕ} (hc : canonical i j) {q : Phase} (hq : q ∈ tileAt 1 i j) :
    slopeSq q (T q) < (79/100 : ℝ)^2 := by
  obtain ⟨hI,hJ⟩ := canonical_indices hc
  have hi : i/8 < 64 := by omega
  have hj : j/8 < 128 := by omega
  let p := candidate K (i/8) (j/8)
  let d := S.leaf i j hc
  have hcp : q ∈ parentCell p.cell := by
    have he := get_index K hi hj
    have hq' := parent_mem_of_finest hq
    simpa only [p,candidate,parentCell,parentTile,mem_ofPred_eq,he.1,he.2] using hq'
  have htp : T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) := by
    simpa only [p,foldedCandidate,foldParentRow,ite_eq_left hi] using
      ht (i/8) (by omega) (j/8) hj q (parent_mem_of_finest hq)
  have hd : q ∈ tileAt (factor (S.level i j hc)) (i/factor (S.level i j hc))
      (j/factor (S.level i j hc)) := by
    apply tileAt_div _ _ i j hq
    generalize S.level i j hc = k
    fin_cases k <;> decide
  have ho := S.overlap i j hc
  let m := max p.cell.lo d.lo
  have mono := q48_strictMono.monotone
  have hI : (Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) ∩
      Icc (q48 d.lo : ℝ) (q48 d.hi)).Nonempty :=
    ⟨q48 m,⟨mono (le_max_left _ _),mono (ho.trans (min_le_left _ _))⟩,
      ⟨mono (le_max_right _ _),mono (ho.trans (min_le_right _ _))⟩⟩
  obtain ⟨u,hu,hzu⟩ := d.slab.exists_root hd
  have hu' := Ioo_subset_Icc_self hu
  have h := get_checked K hi hj
  rw [(parentSlab p h.data h.geometry).agree d.slab hcp hd hI htp hu' (hz q) hzu]
  exact d.slope q hd u hu'

/-- A verified quarter atlas controls the actual graph on the entire plane.
Swap invariance uses the analytic monotonicity above the certified graph,
so the symmetry reduction introduces no cross-parent overlap guards. -/
theorem slope_from_quarter (K : Catalog) (S : QuarterCover K)
    {T : Phase → ℝ} (hT : Continuous T) (hpos : ∀ q, 0 ≤ T q)
    (hz : ∀ q, G q (T q) = 0)
    (hper : ∀ q a b, T (phaseShift q a b) = T q)
    (hm : ∀ q, T (mirrorPhase q) = T q)
    (ht : FoldedHeight K T) (hV : ParentVertical K) :
    ∀ q, slopeSq q (T q) < (79/100 : ℝ)^2 := by
  have hSwap := selected_root_swap hT hper hpos hz (vertical_from_catalog K hV hper ht)
  have lower (i j : ℕ) (h : i+j ≤ 1023) (r : Phase) (hr : r ∈ tileAt 1 i j) :
      slopeSq r (T r) < (79/100 : ℝ)^2 := by
    by_cases hij : i ≤ j
    · exact source_slope K S hz ht ⟨hij,h⟩ hr
    · have hr' : swapPhase r ∈ tileAt 1 j i := ⟨hr.2,hr.1⟩
      have hs := source_slope K S hz ht ⟨show j ≤ i by omega,show j+i ≤ 1023 by omega⟩ hr'
      simpa only [hSwap,slopeSq_swapPhase] using hs
  intro q
  obtain ⟨i,j,a,b,hi,hj,hq⟩ := finite_tile_shift q
  let r := phaseShift q a b
  have hs : slopeSq r (T r) < (79/100 : ℝ)^2 := by
    by_cases h : i+j ≤ 1023
    · exact lower i j h r hq
    · have hmr : mirrorPhase r ∈ tileAt 1 (1023-i) (1023-j) := by
        exact ⟨by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hj (by simpa only [Nat.cast_one,one_mul] using hq.1),
          by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hi (by simpa only [Nat.cast_one,one_mul] using hq.2)⟩
      have h' := lower (1023-i) (1023-j) (by omega) (mirrorPhase r) hmr
      simpa only [slopeSq,hm,slopeSq_mirrorPhase] using h'
  change slopeSq (phaseShift q a b) (T (phaseShift q a b)) < _ at hs
  rw [hper] at hs
  simpa only [slopeSq,phaseShift,phaseU_translate,phaseV_translate,vertical_translate] using hs

#print axioms G_swapPhase
#print axioms selected_root_swap
#print axioms canonical_adaptive_indices
#print axioms slope_from_quarter

end

end ABG4.R42QuarterSlope
