module

public import ABG4.FixedR42EntropyBudget
public import ABG4.IntegerRectSlabs

@[expose] public section
namespace ABG4.FixedR42PeriodicBudget

open Set Finset
open scoped BigOperators ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Cell ABG4.FixedR42EntropyBudget ABG4.Periodic
  ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay ABG4.IntegerRectSlabs

def wrap (i : ℤ) : ℕ := (i % 256).toNat

theorem wrap_cast (i : ℤ) : (wrap i : ℤ) = i % 256 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem wrap_lt (i : ℤ) : wrap i < 256 := by
  have h := Int.emod_lt_of_pos i (by norm_num : (0:ℤ) < 256)
  rw [← wrap_cast] at h
  exact_mod_cast h

theorem wrap_nat (i : ℕ) (h : i < 256) : wrap (i : ℤ) = i := by
  have hi : (i : ℤ) < 256 := by exact_mod_cast h
  exact Int.ofNat.inj ((wrap_cast (i : ℤ)).trans
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) hi))

theorem wrap_shift (i a : ℤ) : wrap (i + a*256) = wrap i := by
  unfold wrap
  rw [Int.add_mul_emod_self_right]

theorem wrap_succ (i : ℤ) : wrap (i+1) = (wrap i+1)%256 := by
  have h0 := wrap_cast i
  have h1 := wrap_cast (i+1)
  omega

theorem rect_nat (i j : ℕ) (q : Phase) :
    q ∈ rect (2*radius) (j,i) ↔ q.1 ∈ tile radius j ∧ q.2 ∈ tile radius i := by
  have hr : 0 < 2*radius := by linarith [radius_pos]
  have coord (k : ℕ) (x : ℝ) :
      x/(2*radius) ∈ Set.Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ)+1) ↔ x ∈ tile radius k := by
    simp only [Set.mem_Icc, tile, cut, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ hr, div_le_iff₀ hr]
    rw [mul_comm (k:ℝ), mul_comm ((k:ℝ)+1)]
  exact and_congr (coord j q.1) (coord i q.2)

theorem full_side : (2*radius)*256 = 2*Real.pi := by
  simpa only [cut, Nat.cast_ofNat] using full_period

def arrayCandidate (c : ℕ → ℕ → Candidate) (u : Site) : Candidate :=
  c (wrap u.2) (wrap u.1)

noncomputable def low (c : ℕ → ℕ → Candidate) (u : Site) : ℝ := q48 (arrayCandidate c u).cell.lo
noncomputable def high (c : ℕ → ℕ → Candidate) (u : Site) : ℝ := q48 (arrayCandidate c u).cell.hi
noncomputable def slope (c : ℕ → ℕ → Candidate) (u : Site) : ℝ :=
  let d := arrayCandidate c u
  derivativeBound d.cell (jetAt d) (Lower d)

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
    (hidx : ∀ i < 256, ∀ j < 256, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 256, ∀ j < 256, DataGuard (c i j) ∧ GeometryGuard (c i j))
    (u : Site) : Slab (rect (2*radius) u) (low c u) (high c u) (slope c u) := by
  let d := arrayCandidate c u
  let i := wrap u.2
  let j := wrap u.1
  let ix := u.1 / 256
  let iy := u.2 / 256
  have hi : i < 256 := wrap_lt _
  have hj : j < 256 := wrap_lt _
  have hix : u.1 = (j:ℤ)+ix*256 := by
    dsimp only [j,ix]
    rw [wrap_cast]
    omega
  have hiy : u.2 = (i:ℤ)+iy*256 := by
    dsimp only [i,iy]
    rw [wrap_cast]
    omega
  have hd : Proof d.cell (slope c u) := proved d (hg i hi j hj).1 (hg i hi j hj).2
  have on_cell (q : Phase) (hq : q ∈ rect (2*radius) u) :
      ∃ p ∈ FixedR42Cell.phaseCell d.cell, phaseShift p ix iy = q := by
    let p := phaseShift q (-ix) (-iy)
    have hp := phaseShift_mem_rect (a := 2*radius) (by linarith [radius_pos] : 2*radius ≠ 0)
      (N := 256) full_side hq (-ix) (-iy)
    have he : siteShift 256 u (-ix) (-iy) = ((j : ℤ),(i : ℤ)) := by
      unfold siteShift
      ext
      · change u.1 + -ix*256 = (j:ℤ)
        omega
      · change u.2 + -iy*256 = (i:ℤ)
        omega
    rw [he, rect_nat i j] at hp
    refine ⟨p, ?_, ?_⟩
    · apply (phaseCell_iff_tile d.cell p).2
      change p.1 ∈ tile radius (c i j).cell.j ∧ p.2 ∈ tile radius (c i j).cell.i
      rw [(hidx i hi j hj).1, (hidx i hi j hj).2]
      exact hp
    · dsimp [p, phaseShift]
      push_cast
      ext <;> ring
  refine ⟨hd.slab.width, hd.slab.slope_pos, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, G_translate]
    exact hd.slab.lower p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, G_translate]
    exact hd.slab.upper p hp
  · intro q hq z hz
    obtain ⟨p,hp,rfl⟩ := on_cell q hq
    rw [phaseShift, vertical_translate]
    exact hd.slab.slope p hp z hz

/-- Cellwise replay and integer aggregate comparisons construct the positive
periodic branch and establish the requested entropy bound. -/
theorem periodic_entropy_of_cells
    (c : ℕ → ℕ → Candidate) (B : ℕ → ℕ → CellBounds)
    (hidx : ∀ i < 256, ∀ j < 256, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 256, ∀ j < 256, DataGuard (c i j) ∧ GeometryGuard (c i j))
    (hh : ∀ i < 256, ∀ j < 256, ShareGuard (c i j) (c i ((j+1)%256)))
    (hv : ∀ i < 256, ∀ j < 256, ShareGuard (c i j) (c ((i+1)%256) j))
    (he : ∀ i < 256, ∀ j < 256, EntropyGuard (c i j) (B i j))
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, midpointBudget (B i j)) * 10^7
        ≤ (-35503 : ℤ)*256^2*denom precision)
    (hfour : (∑ i ∈ range 256, ∑ j ∈ range 256, fourthBudget (B i j))
        ≤ (755 : ℤ)*256^2*denom precision) :
    ∃ T : Phase → ℝ, ContDiff ℝ 4 T ∧ (∀ q, 0 < T q) ∧
      (∀ q, G q (T q) = 0) ∧ (∀ q, 0 < vertical q (T q)) ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧
      periodMean T < -(3549/1000000 : ℝ) := by
  have edges : FaceAdjacent (low c) (high c) := by
    intro x y
    constructor
    · simpa only [Share, low, high, arrayCandidate, wrap_succ] using
        shareGuard_sound _ _ (hh (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
    · simpa only [Share, low, high, arrayCandidate, wrap_succ] using
        shareGuard_sound _ _ (hv (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
  have hlo (u : Site) (x y : ℤ) : low c (siteShift 256 u x y) = low c u := by
    simp only [low, arrayCandidate, siteShift, Nat.cast_ofNat, wrap_shift]
  have hhi (u : Site) (x y : ℤ) : high c (siteShift 256 u x y) = high c u := by
    simp only [high, arrayCandidate, siteShift, Nat.cast_ofNat, wrap_shift]
  obtain ⟨T,hT,hTper,hb⟩ := periodic_rect_graph
    (by linarith [radius_pos] : 2*radius ≠ 0) (N := 256) full_side
    (periodic_slab c hidx hg) edges hlo hhi
  have ht (q : Phase) : ∃ u, q ∈ rect (2*radius) u := by
    have hq : q ∈ ⋃ u, rect (2*radius) u := by rw [rect_cover]; exact mem_univ q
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
    have hlo' : 0 < low c u := (proved _ h.1 h.2).positive
    exact hlo'.trans (hb u q hu).1.1
  have hT₄ := root_smooth_four hT.continuous h0 hp
  refine ⟨T,hT₄,hpositive,h0,hp,hTper, ?_⟩
  apply entropy_of_cells hT₄ h0 hp hTper c B hidx hg he _ hm hfour
  intro i hi j hj q hq
  have hc : q ∈ rect (2*radius) ((j : ℤ),(i : ℤ)) := by
    rw [rect_nat i j q]
    simpa only [(hidx i hi j hj).1, (hidx i hi j hj).2] using (phaseCell_iff_tile _ q).1 hq
  have h := Ioo_subset_Icc_self (hb ((j : ℤ),(i : ℤ)) q hc).1
  simpa only [low, high, arrayCandidate, wrap_nat i hi, wrap_nat j hj] using h

end ABG4.FixedR42PeriodicBudget
