module

public import ABG4.FixedR42Parent
public import ABG4.FixedR42PeriodicBudget
public import ABG4.FixedR42MidpointFast

@[expose] public section
namespace ABG4.FixedR42MixedBudget

open Set Finset
open scoped BigOperators ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Center ABG4.FixedR42Cell ABG4.FixedR42Entropy ABG4.FixedR42EntropyBudget
  ABG4.FixedR42PeriodicBudget ABG4.FixedR42Parent ABG4.FixedExprCertificate
  ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.R42MixedQuadrature
  ABG4.MaterializedPhase256 ABG4.ModalPartialJet ABG4.RowReplay ABG4.IntegerRectSlabs

/-- The fine grid certifies only point values. The parent slab supplies the
positive vertical derivative and identifies its selected root. -/
def PointGuard (c p : Candidate) (B : Fixed precision) : Prop :=
  DataGuard c ∧ 0 < c.cell.lo ∧ c.cell.lo < c.cell.z ∧ MidGuard c.cell (jetAt c) (Lower c) ∧
    p.cell.lo ≤ c.cell.mlo ∧ c.cell.mhi ≤ p.cell.hi ∧ midpointDensityFast c = some B

instance (c p : Candidate) (B : Fixed precision) : Decidable (PointGuard c p B) := by
  unfold PointGuard
  infer_instance

private theorem pointRoot (c : Candidate) (hd : DataGuard c)
    (hl : 0 < c.cell.lo) (hz : c.cell.lo < c.cell.z)
    (hm : MidGuard c.cell (jetAt c) (Lower c)) :
    ∃ s ∈ Icc (q48 c.cell.mlo : ℝ) (q48 c.cell.mhi), G (center c.cell.i c.cell.j) s = 0 := by
  rcases hm with ⟨ml,mm,_mh,hL,hU⟩
  have H (z : ℤ) (hlo : c.cell.lo ≤ z) :
      (endpointValue c.cell (jetAt c) (Lower c) z).Has (G (center c.cell.i c.cell.j) (q48 z : ℝ)) := by
    have hZ : (exact48 (z-c.cell.z)).Has ((q48 z : ℝ)-q48 c.cell.z) := by
      rw [← q48_difference]
      exact exact48_sound _
    simpa only [endpointValue, add_zero, Prod.mk.eta, raw_zero] using
      rawFixed_sound c.cell (jetAt c) (Lower c) (jetGuard_sound c (hl.trans hz).le hd.1 hd.2.2)
        (expGuard_sound hl.le hd.2.1) (q48_strictMono.monotone hz.le) zero
        zeroFixed_sound zeroFixed_sound hZ (q48_strictMono.monotone hlo)
  have Glo : G (center c.cell.i c.cell.j) (q48 c.cell.mlo : ℝ) < 0 := by
    have h := (H _ ml).2.trans_lt (show ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mlo).hi : ℝ) < 0
      by exact_mod_cast hL)
    exact (mul_lt_mul_iff_of_pos_right (denom_real_pos _)).mp (by simpa only [zero_mul] using h)
  have Ghi : 0 < G (center c.cell.i c.cell.j) (q48 c.cell.mhi : ℝ) := by
    have h := (show (0:ℝ) < ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mhi).lo : ℝ)
      by exact_mod_cast hU).trans_le (H _ (ml.trans mm)).1
    exact (mul_pos_iff_of_pos_right (denom_real_pos _)).mp h
  have hc := continuous_iff_continuousAt.mpr (fun z => (vertical_deriv (center c.cell.i c.cell.j) z).continuousAt)
  exact intermediate_value_Icc (q48_strictMono.monotone mm) hc.continuousOn ⟨Glo.le,Ghi.le⟩

/-- The signed root bracket is contained in the parent slab at the fine
center. Its root is therefore the same as the root defining the density. -/
theorem point_sound (c p : Candidate) {B : Fixed precision} (h : PointGuard c p B)
    (hpd : ParentData p) (hpg : ParentGeometry p)
    {T : Phase → ℝ} (hzero : ∀ q, G q (T q) = 0)
    (hphase : center c.cell.i c.cell.j ∈ parentCell p.cell)
    (ht : T (center c.cell.i c.cell.j) ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    B.Has (H T (center c.cell.i c.cell.j)) := by
  obtain ⟨hd, hlo, hcz, hm, hml, hmh, hB⟩ := h
  let q := center c.cell.i c.cell.j
  obtain ⟨s,hs,hzs⟩ := pointRoot c hd hlo hcz hm
  have hs' : s ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) :=
    ⟨(q48_strictMono.monotone hml).trans hs.1, hs.2.trans (q48_strictMono.monotone hmh)⟩
  have heq : T q = s := ((parentSlab p hpd hpg).mono hphase).injOn ht hs' ((hzero q).trans hzs.symm)
  have b (a : Index) : (midpointRaw c a).Has (raw a q (T q)) := by
    have h := rawFixed_sound c.cell (jetAt c) (Lower c)
      (jetGuard_sound c (hlo.trans hcz).le hd.1 hd.2.2) (expGuard_sound hlo.le hd.2.1)
      (q48_strictMono.monotone hcz.le) a zeroFixed_sound zeroFixed_sound
      (wholeDepth_sound {c.cell with lo:=c.cell.mlo,hi:=c.cell.mhi} (heq.symm ▸ hs))
      ((q48_strictMono.monotone hm.1).trans (heq.symm ▸ hs.1))
    simpa only [midpointRaw, add_zero, Prod.mk.eta] using h
  have hcoord := raw_first_coordinates q (T q)
  rw [midpointDensityFast_eq] at hB
  exact fixedDensity_sound (T := T)
    (hcoord.2.1 ▸ b eU) (hcoord.2.2 ▸ b eV) (hcoord.1 ▸ b eZ) hB

private theorem radius_def : radius = Real.pi/256 := rfl

private theorem tileMid (a : ℝ) (ha : 0 < a) (i : ℕ) : middle a i ∈ tile a i := by
  unfold middle tile cut
  push_cast
  constructor <;> linarith

/-- Integer aggregate data for two grids, conditional on the selected parent
graph. No fine-cell derivative enclosure is needed for this implication. -/
theorem entropy_of_parent_graph {T : Phase → ℝ}
    (hT : ContDiff ℝ 4 T)
    (hz : ∀ q, G q (T q) = 0)
    (hp : ∀ q, 0 < vertical q (T q))
    (hper : ∀ (q : Phase) (i j : ℤ), T (phaseShift q i j) = T q)
    (c p : ℕ → ℕ → Candidate)
    (B : ℕ → ℕ → Fixed precision) (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (hf : ∀ i < 256, ∀ j < 256, (c i j).cell.i = i ∧ (c i j).cell.j = j ∧
      PointGuard (c i j) (p (i/2) (j/2)) (B i j))
    (hc : ∀ i < 128, ∀ j < 128, (p i j).cell.i = i ∧ (p i j).cell.j = j ∧
      ParentData (p i j) ∧ ParentGeometry (p i j) ∧ fourthFixed precision (parentRaw (p i j)) = some (W i j))
    (ht : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentCell (p i j).cell,
      T q ∈ Icc (q48 (p i j).cell.lo : ℝ) (q48 (p i j).cell.hi))
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, (B i j).hi) * 10^7
        ≤ (-35503 : ℤ)*256^2*denom precision)
    (hfour : (∑ i ∈ range 128, ∑ j ∈ range 128, (absMax (W i j).1 + absMax (W i j).2))
        ≤ (2500 : ℤ)*128^2*denom precision) :
    periodMean T < -(3549/1000000 : ℝ) := by
  let D : ℝ := denom precision
  have Dpos : 0 < D := denom_real_pos precision
  let Mx (x y : ℕ) : ℝ := (absMax (W y x).1 : ℝ)/D
  let My (x y : ℕ) : ℝ := (absMax (W y x).2 : ℝ)/D
  apply entropy_of_parent_fourth_boxes hT hp hper Mx My
  · intro x hx y hy u hu v hv
    obtain ⟨hi,hj,hd,hg,hW⟩ := hc y hy x hx
    have hphase : (u,v) ∈ parentCell (p y x).cell := by
      simpa only [parentCell, mem_ofPred_eq, hi, hj] using And.intro hu hv
    obtain ⟨hU,hV⟩ := actual_parent_fourth (p y x) hd hg (hT.of_le (by norm_num)) hz
      hphase (ht y hy x hx _ hphase) hW
    exact ⟨(le_div_iff₀ Dpos).2 (absMax_scaled hU), (le_div_iff₀ Dpos).2 (absMax_scaled hV)⟩
  · have hs := bounded_mul_sum (range 256) (range 256)
        (f := fun i j => H T (middle radius j,middle radius i)) (b := fun i j => (B i j).hi) (by
          intro i hi j hj
          have hi' := mem_range.mp hi
          have hj' := mem_range.mp hj
          have hip : i/2 < 128 := by omega
          have hjp : j/2 < 128 := by omega
          obtain ⟨hfi,hfj,hguard⟩ := hf i hi' j hj'
          obtain ⟨hci,hcj,hd,hg,_⟩ := hc (i/2) hip (j/2) hjp
          have hphase : center (c i j).cell.i (c i j).cell.j ∈ parentCell (p (i/2) (j/2)).cell := by
            simp only [center_eq_middle, ← radius_def, hfi,hfj,parentCell,mem_ofPred_eq,hci,hcj]
            exact ⟨tile_subset_parent _ (tileMid _ radius_pos _), tile_subset_parent _ (tileMid _ radius_pos _)⟩
          have h := point_sound (c i j) (p (i/2) (j/2)) hguard hd hg hz hphase
            (ht (i/2) hip (j/2) hjp _ hphase)
          simpa only [center_eq_middle, ← radius_def, hfi,hfj] using h.2)
    have hmR : ((∑ i ∈ range 256, ∑ j ∈ range 256, (B i j).hi : ℤ) : ℝ)*10^7
        ≤ (-35503 : ℝ)*256^2*D := by
      dsimp only [D]
      exact_mod_cast hm
    rw [sum_comm (s := range 256) (t := range 256)]
    apply (div_le_iff₀ (by positivity : 0 < (256:ℝ)^2)).2
    apply (mul_le_mul_iff_of_pos_right Dpos).mp
    nlinarith only [hs, hmR]
  · have hfourR : ((∑ i ∈ range 128, ∑ j ∈ range 128, (absMax (W i j).1 + absMax (W i j).2) : ℤ) : ℝ)
        ≤ (2500 : ℝ)*128^2*D := by
      dsimp only [D]
      exact_mod_cast hfour
    simp only [Mx, My, ← add_div, ← sum_div]
    rw [sum_comm (s := range 128) (t := range 128)]
    simp only [Int.cast_sum, Int.cast_add] at hfourR
    rw [div_div, mul_comm D]
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using hfourR)

end ABG4.FixedR42MixedBudget
