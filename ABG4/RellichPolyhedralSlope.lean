module

public import ABG4.PhysicalStage
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace ABG4.PhysicalStage.CapProfile

open Set Filter Harmonic
open scoped NNReal Topology

/-- A common Lipschitz bound for the affine heights holds for the glued
height on the whole plane. The cells only need to form a finite closed cover. -/
theorem height_lipschitzWith_of_cells (P : CapProfile) {K : ℝ≥0}
    (hLip : ∀ i, LipschitzWith K (P.affineHeight i)) : LipschitzWith K P.height := by
  have hlocal (x : Ambient 2) : ∀ᶠ y in 𝓝 x, dist (P.height x) (P.height y) ≤
      (K : ℝ) * dist x y := by
    have hcells : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ P.cell i → x ∈ P.cell i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hx : x ∈ P.cell i
      · exact Eventually.of_forall fun _ _ => hx
      · have hav : ∀ᶠ y in 𝓝 x, y ∉ P.cell i := (P.closedCell i).isOpen_compl.mem_nhds hx
        exact hav.mono fun _ hy hyi => (hy hyi).elim
    filter_upwards [hcells] with y hy
    obtain ⟨i, hyi⟩ := P.exists_cell y
    rw [P.height_eq (hy i hyi), P.height_eq hyi]
    exact (hLip i).dist_le_mul x y
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  let γ : ℝ → Ambient 2 := AffineMap.lineMap a b
  let f : ℝ → ℝ := P.height ∘ γ
  let D : ℝ := (K : ℝ) * dist a b
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hf : Continuous f := P.continuous_height.comp hγ
  let S := Icc (0 : ℝ) 1 ∩ {t | dist (f 0) (f t) ≤ D * t}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (continuous_const.dist hf) (continuous_const.mul continuous_id))
  obtain ⟨t, ht⟩ := hS.exists_isGreatest ⟨0, by simp [S]⟩
  have htS : t ∈ Icc (0 : ℝ) 1 ∧ dist (f 0) (f t) ≤ D * t := ht.1
  have htone : t = 1 := by
    by_contra hne
    have htlt := lt_of_le_of_ne htS.1.2 hne
    have hnear : ∀ᶠ s in 𝓝 t, dist (f t) (f s) ≤ (K : ℝ) * dist (γ t) (γ s) :=
      hγ.continuousAt.tendsto.eventually (hlocal (γ t))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    obtain ⟨s, hts, hsmin⟩ := exists_between (lt_min htlt (lt_add_of_pos_right t hε))
    have hsone : s ≤ 1 := (hsmin.trans_le (min_le_left _ _)).le
    have hse : s < t + ε := hsmin.trans_le (min_le_right _ _)
    have hsb : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts.le)]
      exact sub_lt_iff_lt_add'.mpr hse
    have hdist : dist (γ t) (γ s) = (s - t) * dist a b := by
      change dist (AffineMap.lineMap a b t) (AffineMap.lineMap a b s) = _
      rw [dist_lineMap_lineMap, dist_comm t s, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hts.le)]
    have hstep : dist (f t) (f s) ≤ D * (s - t) := by
      calc
        dist (f t) (f s) ≤ (K : ℝ) * dist (γ t) (γ s) := hball hsb
        _ = D * (s - t) := by
          rw [hdist]
          unfold D
          ring
    have hsS : s ∈ S := ⟨⟨htS.1.1.trans hts.le, hsone⟩, by
      calc
        dist (f 0) (f s) ≤ dist (f 0) (f t) + dist (f t) (f s) := dist_triangle _ _ _
        _ ≤ D * t + D * (s - t) := add_le_add htS.2 hstep
        _ = D * s := by ring⟩
    exact hts.not_ge (ht.2 hsS)
  simpa [f, γ, D, htone] using htS.2

end ABG4.PhysicalStage.CapProfile
