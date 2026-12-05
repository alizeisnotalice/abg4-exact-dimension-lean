module

public import ABG4.FixedR42Entropy

@[expose] public section
namespace ABG4.FixedR42EntropyBudget

open Set Finset
open scoped BigOperators ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Cell ABG4.FixedR42Entropy ABG4.FixedExprCertificate ABG4.MaterializedPhase256
  ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay

structure CellBounds where
  midpoint : Fixed precision
  u : Fixed precision
  v : Fixed precision
deriving Repr

def EntropyGuard (c : Candidate) (B : CellBounds) : Prop :=
  midpointDensity c = some B.midpoint ∧ fourthFixed precision (slabRaw c) = some (B.u, B.v)

instance (c : Candidate) (B : CellBounds) : Decidable (EntropyGuard c B) := by
  unfold EntropyGuard
  infer_instance

def midpointBudget (B : CellBounds) : ℤ := B.midpoint.hi
def fourthBudget (B : CellBounds) : ℤ := absMax B.u + absMax B.v

theorem absMax_scaled {p : ℕ} {B : Fixed p} {r : ℝ} (h : B.Has r) :
    |r| * (denom p : ℝ) ≤ (absMax B : ℝ) := by
  have hm : |r| * (denom p : ℝ) = |r * (denom p : ℝ)| := by
    rw [abs_mul, abs_of_pos (denom_real_pos p)]
  rw [absMax, Int.cast_max, Int.cast_abs, Int.cast_abs, hm, abs_le]
  constructor
  · have hlo : -max |(B.lo : ℝ)| |(B.hi : ℝ)| ≤ (B.lo : ℝ) :=
      (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
    exact hlo.trans h.1
  · exact h.2.trans ((le_abs_self _).trans (le_max_right _ _))

theorem cell_scales (c : Candidate) (B : CellBounds) (hd : DataGuard c) (hg : GeometryGuard c)
    (he : EntropyGuard c B) {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hz : ∀ q, G q (T q) = 0)
    (ht : ∀ q ∈ FixedR42Cell.phaseCell c.cell, T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) :
    H T (center c.cell.i c.cell.j) * (denom precision : ℝ) ≤ (midpointBudget B : ℝ) ∧
    ∀ q ∈ FixedR42Cell.phaseCell c.cell,
      |iteratedDeriv 4 (fun x => H T (x,q.2)) q.1| * (denom precision : ℝ) ≤ (absMax B.u : ℝ) ∧
      |iteratedDeriv 4 (fun y => H T (q.1,y)) q.2| * (denom precision : ℝ) ≤ (absMax B.v : ℝ) := by
  have h0 : (0:ℝ) ∈ Icc (-radius) radius :=
    ⟨by linarith [radius_pos],radius_pos.le⟩
  have hc : center c.cell.i c.cell.j ∈ FixedR42Cell.phaseCell c.cell := by
    simpa only [FixedR42Cell.phaseCell, mem_ofPred_eq, sub_self] using And.intro h0 h0
  refine ⟨(midpointDensity_sound c hd hg hz (ht _ hc) he.1).2, ?_⟩
  intro q hq
  have hh := actual_fourth_on_slab c hd hg hT hz hq (ht q hq) he.2
  exact ⟨absMax_scaled hh.1, absMax_scaled hh.2⟩

theorem bounded_mul_sum {α : Type} {β : Type} (I : Finset α) (J : Finset β)
    {f : α → β → ℝ} {b : α → β → ℤ}
    (h : ∀ i ∈ I, ∀ j ∈ J, f i j * (denom precision : ℝ) ≤ (b i j : ℝ)) :
    (∑ i ∈ I, ∑ j ∈ J, f i j) * (denom precision : ℝ) ≤
      ((∑ i ∈ I, ∑ j ∈ J, b i j : ℤ) : ℝ) := by
  simp only [sum_mul, Int.cast_sum]
  exact sum_le_sum (fun i hi => sum_le_sum (h i hi))

theorem phaseCell_iff_tile (d : Proposal) (q : Phase) :
    q ∈ FixedR42Cell.phaseCell d ↔ q.1 ∈ tile radius d.j ∧ q.2 ∈ tile radius d.i := by
  rw [FixedR42Cell.phaseCell]
  simp only [mem_ofPred_eq, center_eq_middle]
  have equiv (i : ℕ) (x : ℝ) :
      x - middle radius i ∈ Icc (-radius) radius ↔ x ∈ tile radius i := by
    have next : cut radius (i+1) = cut radius i + 2*radius := by simp [cut]; ring
    rw [tile, middle, next]
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  exact and_congr (equiv d.j q.1) (equiv d.i q.2)

/-- The grid is indexed by row first. The quadrature uses the phase x index first. -/
theorem entropy_of_cells {T : Phase → ℝ}
    (hT : ContDiff ℝ 4 T)
    (hz : ∀ q, G q (T q) = 0)
    (hp : ∀ q, 0 < vertical q (T q))
    (hper : ∀ (q : Phase) (i j : ℤ),
      T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = T q)
    (c : ℕ → ℕ → Candidate) (B : ℕ → ℕ → CellBounds)
    (hidx : ∀ i < 256, ∀ j < 256, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 256, ∀ j < 256, DataGuard (c i j) ∧ GeometryGuard (c i j))
    (he : ∀ i < 256, ∀ j < 256, EntropyGuard (c i j) (B i j))
    (ht : ∀ i < 256, ∀ j < 256, ∀ q ∈ FixedR42Cell.phaseCell (c i j).cell,
      T q ∈ Icc (q48 (c i j).cell.lo : ℝ) (q48 (c i j).cell.hi))
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, midpointBudget (B i j)) * 10^7
        ≤ (-35503 : ℤ)*256^2*denom precision)
    (hfour : (∑ i ∈ range 256, ∑ j ∈ range 256, fourthBudget (B i j))
        ≤ (755 : ℤ)*256^2*denom precision) :
    periodMean T < -(3549/1000000 : ℝ) := by
  let D : ℝ := denom precision
  have Dpos : 0 < D := denom_real_pos precision
  let Mx (x y : ℕ) : ℝ := (absMax (B y x).u : ℝ)/D
  let My (x y : ℕ) : ℝ := (absMax (B y x).v : ℝ)/D
  have localBounds (i : ℕ) (hi : i < 256) (j : ℕ) (hj : j < 256) :=
    cell_scales (c i j) (B i j) (hg i hi j hj).1 (hg i hi j hj).2 (he i hi j hj)
      (hT.of_le (by norm_num)) hz (ht i hi j hj)
  have tileMid (i : ℕ) : middle radius i ∈ tile radius i := by
    have next : cut radius (i+1) = cut radius i + 2*radius := by simp [cut]; ring
    rw [tile, middle, next]
    exact ⟨by linarith [radius_pos],by linarith [radius_pos]⟩
  apply entropy_of_fourth_boxes hT hp hper Mx My
  · intro x hx y hy u hu v hv
    have hc : (u,v) ∈ FixedR42Cell.phaseCell (c y x).cell := by
      simp only [phaseCell_iff_tile, (hidx y hy x hx).1, (hidx y hy x hx).2]
      exact ⟨hu,hv⟩
    exact (le_div_iff₀ Dpos).2 (localBounds y hy x hx |>.2 (u,v) hc).1
  · intro x hx y hy v hv
    have hc : (middle radius x,v) ∈ FixedR42Cell.phaseCell (c y x).cell := by
      simp only [phaseCell_iff_tile, (hidx y hy x hx).1, (hidx y hy x hx).2]
      exact ⟨tileMid x,hv⟩
    exact (le_div_iff₀ Dpos).2 (localBounds y hy x hx |>.2 (middle radius x,v) hc).2
  · have hs := bounded_mul_sum (range 256) (range 256)
        (f := fun i j => H T (middle radius j,middle radius i))
        (b := fun i j => midpointBudget (B i j)) (by
          intro i hi j hj
          have hi' := mem_range.mp hi
          have hj' := mem_range.mp hj
          simpa only [center_eq_middle, radius, (hidx i hi' j hj').1, (hidx i hi' j hj').2]
            using (localBounds i hi' j hj').1)
    have hmR : ((∑ i ∈ range 256, ∑ j ∈ range 256, midpointBudget (B i j) : ℤ) : ℝ)*10^7
        ≤ (-35503 : ℝ)*256^2*D := by
      dsimp only [D]
      exact_mod_cast hm
    rw [sum_comm (s := range 256) (t := range 256)]
    apply (div_le_iff₀ (by positivity : 0 < (256:ℝ)^2)).2
    apply (mul_le_mul_iff_of_pos_right Dpos).mp
    nlinarith only [hs, hmR]
  · have hfourR : ((∑ i ∈ range 256, ∑ j ∈ range 256, fourthBudget (B i j) : ℤ) : ℝ)
        ≤ (755 : ℝ)*256^2*D := by
      dsimp only [D]
      exact_mod_cast hfour
    simp only [Mx, My, ← add_div, ← sum_div]
    rw [sum_comm (s := range 256) (t := range 256)]
    simp only [fourthBudget, Int.cast_sum, Int.cast_add] at hfourR
    rw [div_div, mul_comm D]
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using hfourR)

end ABG4.FixedR42EntropyBudget
