module

public import ABG4.RellichR42FarCapGeometry
public import ABG4.RellichR42FarFinite

@[expose] public section
namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.OrganizedSites ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.RoundedGenerator ABG4.Rellich
open Filter Harmonic MeasureTheory Metric Set
open scoped NNReal Topology

noncomputable section

private theorem r42_mark_linear_le_of_lip {f : Ambient 2 →ᵃ[ℝ] ℝ}
    (hf : LipschitzWith 1 f) : ‖f.linear.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := hf.dist_le_mul x 0
  simp only [NNReal.coe_one, one_mul, dist_zero_right] at h ⊢
  have he : f.linear x = f x - f 0 := by
    rw [← vsub_eq_sub, ← f.linear_apply_vsub]
    simp
  change ‖f.linear x‖ ≤ ‖x‖
  rw [he, Real.norm_eq_abs, ← Real.dist_eq]
  exact h

private theorem r42_physical_mark_norm {v : Ambient 2 → ℝ} (B : GeneratorBounds v) (p : ℝ) (j : ℕ) :
    ∀ i, ‖((profileAt p (positiveProfile B) j).affineHeight i).linear.toContinuousLinearMap‖ ≤ 1 := by
  classical
  by_cases h : highLabel p j
  · rw [profileAt, ite_eq_left h]
    intro i
    apply r42_mark_linear_le_of_lip
    let a := profileIndex.symm i
    change LipschitzWith 1 (profileAffineHeight (roundedNodeHeight v) a)
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    rcases a with (a | a) | a
    · exact (B.centralSlope a x y).trans
        (mul_le_of_le_one_left dist_nonneg (by norm_num [Certificate.slope]))
    · change |(0:ℝ)-0| ≤ dist x y
      simpa only [sub_self,abs_zero] using dist_nonneg
    · change |(0:ℝ)-0| ≤ dist x y
      simpa only [sub_self,abs_zero] using dist_nonneg
  · rw [profileAt, ite_eq_right h]
    intro _
    change ‖(0 : Ambient 2 →L[ℝ] ℝ)‖ ≤ 1
    simp

private theorem r42_stage_width_monotone {v : Ambient 2 → ℝ} (p : ℝ) {j n : ℕ}
    (hj : j ≤ n) : octadicScale (exponent v p n) ≤ octadicScale (exponent v p j) := by
  have h : exponent v p j ≤ exponent v p n :=
    (layout (roundedNodeHeight v) p).physical_exponent_monotone hj
  unfold octadicScale
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_right₀ (by norm_num) h)

/-- Every old finite-stage cap at the current site width has an actual
marked graph for the fixed quantitative local Rellich cutoff. -/
theorem r42_actual_stage_old_cap_shape {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (n : ℕ) (o : Space) {z : Space}
    (hz : z ∈ frontier (r42PostSiteDomain (stage B p n) o (octadicScale (exponent v p n)))) :
    let A := r42PostSiteDomain (stage B p n) o (octadicScale (exponent v p n))
    ∃ (L : Space ≃ₗᵢ[ℝ] Space) (o' : Space) (P' : CapProfile) (O : Set (Phase × ℝ)),
      let F := exitSimilarity o' (show 0 < (1/32:ℝ) by norm_num) L
      F r42FarCapCenter = z ∧ IsOpen O ∧
      LipschitzWith 1 P'.height ∧
      (∀ i, ‖(P'.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1) ∧
      rellichGraphCap (P'.height ∘ rellichHorizontalPoint) (1/16) (1/128) ⊆ O ∧
      rellichCartesianPoint ⁻¹' ball r42FarCapCenter (1/128) ⊆ O ∧
      ∀ w ∈ O, rellichCartesianPoint w ∈ F ⁻¹' A ↔ P'.height (rellichHorizontalPoint w.1) < w.2 := by
  intro A
  let t := octadicScale (exponent v p n)
  have ht : 0 < t := octadicScale_pos _
  let s := t/160
  have hs : 0 < s := by dsimp [s]; positivity
  let F := exitSimilarity o ht (LinearIsometryEquiv.refl ℝ Space)
  let D := stage B p n
  have hD : IsOpen D := fluidStage_open _ _ _ _
  have hA : IsOpen A := r42PostSiteDomain_isOpen hD o t
  have hFz : F z ∈ frontier D := by
    change z ∈ F ⁻¹' frontier D
    rw [F.preimage_frontier]
    exact hz
  have hwidth : ∀ j < n, 160*s ≤ octadicScale (exponent v p j) := by
    intro j hj
    have hh := r42_stage_width_monotone (v := v) p hj.le
    dsimp [s,t]
    linarith only [hh]
  obtain ⟨C,P,hP,hForm⟩ := finite_stage_marked_graph_chart B p (profileSlope_of_generatorBounds B p) hs n hwidth hFz
  have hLip : LipschitzWith 1 P.height := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← hP]
    exact (C.slope x y).trans (mul_le_of_le_one_left dist_nonneg (by norm_num [Certificate.slope]))
  have hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1 := by
    rcases hForm with h | ⟨j,h⟩
    · rw [h]
      intro _
      change ‖(0 : Ambient 2 →L[ℝ] ℝ)‖ ≤ 1
      simp
    · rw [h]
      exact r42_physical_mark_norm B p j
  let Q := C.chart
  let w := octadicScale Q.exponent
  have hw : 0 < w := octadicScale_pos _
  let c := t⁻¹ • (Q.center-o)
  let J := exitSimilarity c (show 0 < w/t from div_pos hw ht) Q.frame
  have hJ (x : Space) : F (J x) = Q.chart x := by
    change o+t • (t⁻¹ • (Q.center-o)+(w/t) • Q.frame x) = Q.center+w • Q.frame x
    have htw : t*(w/t) = w := by field_simp
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, htw]
    abel
  have hChart (x : Space) (hx : x ∈ ball z (1/160)) :
      x ∈ A ↔ P.height (dropLast (J.symm x)) < planarHeight (J.symm x) := by
    have hFball : F x ∈ ball (F z) s := by
      rw [mem_ball, dist_eq_norm]
      change ‖o+t • x-(o+t • z)‖ < s
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left (mem_ball.mp hx) ht).trans_eq (by dsimp [s]; ring)
    have he : C.chart.chart.symm (F x) = J.symm x := by
      apply Q.chart.injective
      rw [Q.chart.apply_symm_apply, ← hJ, J.apply_symm_apply]
    change F x ∈ D ↔ _
    rw [C.fluid _ hFball, hP, he]
    rfl
  obtain ⟨o',P',O,h⟩ := r42_far_cap_shape_of_old_marked_chart hA hz P hLip hSlope c
    (div_pos hw ht) Q.frame hChart
  exact ⟨Q.frame,o',P',O,h⟩

#print axioms r42_actual_stage_old_cap_shape

end

end ABG4.Periodic
