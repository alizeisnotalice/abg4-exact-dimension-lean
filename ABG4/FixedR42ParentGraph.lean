module

public import ABG4.FixedR42MixedBudget

@[expose] public section
namespace ABG4.FixedR42ParentGraph

open Set Finset
open scoped BigOperators ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Cell ABG4.FixedR42EntropyBudget ABG4.Periodic
  ABG4.FixedR42Parent ABG4.FixedR42MixedBudget ABG4.ModalPartialJet ABG4.FixedExprCertificate ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay ABG4.IntegerRectSlabs

def wrap (i : ℤ) : ℕ := (i % 128).toNat

theorem wrap_cast (i : ℤ) : (wrap i : ℤ) = i % 128 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem wrap_lt (i : ℤ) : wrap i < 128 := by
  have h := Int.emod_lt_of_pos i (by norm_num : (0:ℤ) < 128)
  rw [← wrap_cast] at h
  exact_mod_cast h

theorem wrap_nat (i : ℕ) (h : i < 128) : wrap (i : ℤ) = i := by
  have hi : (i : ℤ) < 128 := by exact_mod_cast h
  exact Int.ofNat.inj ((wrap_cast (i : ℤ)).trans
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) hi))

theorem wrap_shift (i a : ℤ) : wrap (i + a*128) = wrap i := by
  unfold wrap
  rw [Int.add_mul_emod_self_right]

theorem wrap_succ (i : ℤ) : wrap (i+1) = (wrap i+1)%128 := by
  have h0 := wrap_cast i
  have h1 := wrap_cast (i+1)
  omega

private theorem rect_nat (i j : ℕ) (q : Phase) :
    q ∈ rect (2*(2*radius)) (j,i) ↔ q.1 ∈ tile (2*radius) j ∧ q.2 ∈ tile (2*radius) i := by
  have hr : 0 < 2*(2*radius) := by linarith [radius_pos]
  have coord (k : ℕ) (x : ℝ) :
      x/(2*(2*radius)) ∈ Set.Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ)+1) ↔ x ∈ tile (2*radius) k := by
    simp only [Set.mem_Icc, tile, cut, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ hr, div_le_iff₀ hr]
    rw [mul_comm (k:ℝ), mul_comm ((k:ℝ)+1)]
  exact and_congr (coord j q.1) (coord i q.2)

private theorem full_side : (2*(2*radius))*128 = 2*Real.pi := by
  unfold radius
  ring

def arrayCandidate (c : ℕ → ℕ → Candidate) (u : Site) : Candidate :=
  c (wrap u.2) (wrap u.1)

noncomputable def low (c : ℕ → ℕ → Candidate) (u : Site) : ℝ := q48 (arrayCandidate c u).cell.lo
noncomputable def high (c : ℕ → ℕ → Candidate) (u : Site) : ℝ := q48 (arrayCandidate c u).cell.hi
noncomputable def slope (c : ℕ → ℕ → Candidate) (u : Site) : ℝ :=
  let d := arrayCandidate c u
  ((parentRaw d eZ).lo : ℝ)/(denom precision : ℝ)

def ShareGuard (c d : Candidate) : Prop := max c.cell.lo d.cell.lo ≤ min c.cell.hi d.cell.hi

instance (c d : Candidate) : Decidable (ShareGuard c d) := by
  unfold ShareGuard
  infer_instance

private theorem shareGuard_sound (c d : Candidate) (h : ShareGuard c d) :
    (Set.Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi) ∩
      Set.Icc (q48 d.cell.lo : ℝ) (q48 d.cell.hi)).Nonempty := by
  have hm := q48_strictMono.monotone
  exact ⟨q48 (max c.cell.lo d.cell.lo),
    ⟨hm (le_max_left _ _), hm (h.trans (min_le_left _ _))⟩,
    ⟨hm (le_max_right _ _), hm (h.trans (min_le_right _ _))⟩⟩

private theorem periodic_slab (c : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 128, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 128, ∀ j < 128, ParentData (c i j) ∧ ParentGeometry (c i j))
    (u : Site) : Slab (rect (2*(2*radius)) u) (low c u) (high c u) (slope c u) := by
  let d := arrayCandidate c u
  let i := wrap u.2
  let j := wrap u.1
  let ix := u.1 / 128
  let iy := u.2 / 128
  have hi : i < 128 := wrap_lt _
  have hj : j < 128 := wrap_lt _
  have hix : u.1 = (j:ℤ)+ix*128 := by
    dsimp only [j,ix]
    rw [wrap_cast]
    omega
  have hiy : u.2 = (i:ℤ)+iy*128 := by
    dsimp only [i,iy]
    rw [wrap_cast]
    omega
  have hd : Slab (parentCell d.cell) (q48 d.cell.lo) (q48 d.cell.hi) (slope c u) :=
    parentSlab d (hg i hi j hj).1 (hg i hi j hj).2
  have on_cell (q : Phase) (hq : q ∈ rect (2*(2*radius)) u) :
      ∃ p ∈ parentCell d.cell, phaseShift p ix iy = q := by
    let p := phaseShift q (-ix) (-iy)
    have hp := phaseShift_mem_rect (a := 2*(2*radius)) (by linarith [radius_pos] : 2*(2*radius) ≠ 0)
      (N := 128) full_side hq (-ix) (-iy)
    have he : siteShift 128 u (-ix) (-iy) = ((j : ℤ),(i : ℤ)) := by
      unfold siteShift
      ext
      · change u.1 + -ix*128 = (j:ℤ)
        omega
      · change u.2 + -iy*128 = (i:ℤ)
        omega
    rw [he, rect_nat i j] at hp
    refine ⟨p, ?_, ?_⟩
    · change p.1 ∈ tile (2*radius) (c i j).cell.j ∧ p.2 ∈ tile (2*radius) (c i j).cell.i
      rw [(hidx i hi j hj).1, (hidx i hi j hj).2]
      exact hp
    · dsimp [p, phaseShift]
      push_cast
      ext <;> ring
  refine ⟨hd.width, hd.slope_pos, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, G_translate]
    exact hd.lower p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, G_translate]
    exact hd.upper p hp
  · intro q hq z hz
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, vertical_translate]
    exact hd.slope p hp z hz

/-- Construct the global R42 root graph from the coarse grid alone. -/
theorem periodic_parent_graph
    (c : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 128, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 128, ∀ j < 128, ParentData (c i j) ∧ ParentGeometry (c i j))
    (hh : ∀ i < 128, ∀ j < 128, ShareGuard (c i j) (c i ((j+1)%128)))
    (hv : ∀ i < 128, ∀ j < 128, ShareGuard (c i j) (c ((i+1)%128) j)) :
    ∃ T : Phase → ℝ, ContDiff ℝ 4 T ∧ (∀ q, 0 < T q) ∧
      (∀ q, G q (T q) = 0) ∧ (∀ q, 0 < vertical q (T q)) ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧
      (∀ i < 128, ∀ j < 128, ∀ q ∈ parentCell (c i j).cell,
        T q ∈ Icc (q48 (c i j).cell.lo : ℝ) (q48 (c i j).cell.hi)) := by
  have edges : FaceAdjacent (low c) (high c) := by
    intro x y
    constructor
    · simpa only [Share, low, high, arrayCandidate, wrap_succ] using
        shareGuard_sound _ _ (hh (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
    · simpa only [Share, low, high, arrayCandidate, wrap_succ] using
        shareGuard_sound _ _ (hv (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
  have hlo (u : Site) (x y : ℤ) : low c (siteShift 128 u x y) = low c u := by
    simp only [low, arrayCandidate, siteShift, Nat.cast_ofNat, wrap_shift]
  have hhi (u : Site) (x y : ℤ) : high c (siteShift 128 u x y) = high c u := by
    simp only [high, arrayCandidate, siteShift, Nat.cast_ofNat, wrap_shift]
  obtain ⟨T,hT,hTper,hb⟩ := periodic_rect_graph
    (by linarith [radius_pos] : 2*(2*radius) ≠ 0) (N := 128) full_side
    (periodic_slab c hidx hg) edges hlo hhi
  have ht (q : Phase) : ∃ u, q ∈ rect (2*(2*radius)) u := by
    have hq : q ∈ ⋃ u, rect (2*(2*radius)) u := by rw [rect_cover]; exact mem_univ q
    exact mem_iUnion.mp hq
  have h0 (q : Phase) : G q (T q) = 0 := by
    obtain ⟨u,hu⟩ := ht q
    exact (hb u q hu).2.1
  have hp (q : Phase) : 0 < vertical q (T q) := by
    obtain ⟨u,hu⟩ := ht q
    exact (periodic_slab c hidx hg u).slope_pos.trans_le (hb u q hu).2.2
  have hpositive (q : Phase) : 0 < T q := by
    obtain ⟨u,hu⟩ := ht q
    have h := hg (wrap u.2) (wrap_lt _) (wrap u.1) (wrap_lt _)
    have hguard : 0 < (arrayCandidate c u).cell.lo := h.2.1
    have hlo' : 0 < low c u := by
      have h := q48_strictMono hguard
      simpa only [low,q48,Int.cast_zero,zero_div,Rat.cast_zero] using h
    exact hlo'.trans (hb u q hu).1.1
  have hT₄ := root_smooth_four hT.continuous h0 hp
  refine ⟨T,hT₄,hpositive,h0,hp,hTper, ?_⟩
  intro i hi j hj q hq
  have hc : q ∈ rect (2*(2*radius)) ((j : ℤ),(i : ℤ)) := by
    rw [rect_nat i j q]
    simpa only [parentCell, mem_ofPred_eq, (hidx i hi j hj).1, (hidx i hi j hj).2] using hq
  have h := Ioo_subset_Icc_self (hb ((j : ℤ),(i : ℤ)) q hc).1
  simpa only [low, high, arrayCandidate, wrap_nat i hi, wrap_nat j hj] using h

/-- Replay parent slabs and fourth bounds, and sample the finer grid only at
its centers. The input sizes are 128 square parents and 256 square points. -/
theorem periodic_entropy_of_mixed_cells
    (c p : ℕ → ℕ → Candidate)
    (B : ℕ → ℕ → Fixed precision) (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (hf : ∀ i < 256, ∀ j < 256, (c i j).cell.i = i ∧ (c i j).cell.j = j ∧
      PointGuard (c i j) (p (i/2) (j/2)) (B i j))
    (hc : ∀ i < 128, ∀ j < 128, (p i j).cell.i = i ∧ (p i j).cell.j = j ∧
      ParentData (p i j) ∧ ParentGeometry (p i j) ∧ fourthFixed precision (parentRaw (p i j)) = some (W i j))
    (hh : ∀ i < 128, ∀ j < 128, ShareGuard (p i j) (p i ((j+1)%128)))
    (hv : ∀ i < 128, ∀ j < 128, ShareGuard (p i j) (p ((i+1)%128) j))
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, (B i j).hi) * 10^7
        ≤ (-35503 : ℤ)*256^2*denom precision)
    (hfour : (∑ i ∈ range 128, ∑ j ∈ range 128, (absMax (W i j).1 + absMax (W i j).2))
        ≤ (2500 : ℤ)*128^2*denom precision) :
    ∃ T : Phase → ℝ, ContDiff ℝ 4 T ∧ (∀ q, 0 < T q) ∧
      (∀ q, G q (T q) = 0) ∧ (∀ q, 0 < vertical q (T q)) ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧
      periodMean T < -(3549/1000000 : ℝ) ∧
      (∀ i < 128, ∀ j < 128, ∀ q ∈ parentCell (p i j).cell,
        T q ∈ Icc (q48 (p i j).cell.lo : ℝ) (q48 (p i j).cell.hi)) := by
  obtain ⟨T,hT,hpos,hz,hvert,hper,ht⟩ := periodic_parent_graph p
    (fun i hi j hj => ⟨(hc i hi j hj).1,(hc i hi j hj).2.1⟩)
    (fun i hi j hj => ⟨(hc i hi j hj).2.2.1,(hc i hi j hj).2.2.2.1⟩) hh hv
  exact ⟨T,hT,hpos,hz,hvert,hper,entropy_of_parent_graph hT hz hvert hper c p B W hf hc ht hm hfour,ht⟩

end ABG4.FixedR42ParentGraph
