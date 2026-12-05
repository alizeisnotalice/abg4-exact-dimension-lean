module

public import ABG4.RellichCenteredWedgeChart

@[expose] public section

namespace ABG4.Rellich

open InnerProductGeometry
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centered dihedral chart with a prescribed unit direction along the
common edge. The union, intersection and wall tests refer to the same chart. -/
theorem exists_centered_rigid_wedge_chart_along_axis [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (n m v c : E) (hn : n ≠ 0) (hm : m ≠ 0)
    (hθ₀ : 0 < angle n m) (hθ₁ : angle n m ≤ Real.pi / 2)
    (hv : ‖v‖ = 1) (hnv : ⟪n, v⟫_ℝ = 0) (hmv : ⟪m, v⟫_ℝ = 0) :
    ∃ e : WedgePoint ≃ᵃⁱ[ℝ] E, e 0 = c ∧
      (∀ t : ℝ, e (WithLp.toLp 2 ((0 : ℂ), t)) = c + t • v) ∧
      ∀ x : WedgePoint,
      let k := angle n m / 2
      let N := ⟪n, e x - c⟫_ℝ
      let M := ⟪m, e x - c⟫_ℝ
      ((0 < N ∨ 0 < M) ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < Real.pi / 2 + k) ∧
      ((0 < N ∧ 0 < M) ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < Real.pi / 2 - k) ∧
      (‖x.fst‖ * Real.cos (Real.pi / 2 + k) = x.fst.re → N ≤ 0 ∧ M ≤ 0) ∧
      (‖x.fst‖ * Real.cos (Real.pi / 2 - k) = x.fst.re → N ≤ 0 ∨ M ≤ 0) := by
  obtain ⟨e, he₀, hchart⟩ := exists_centered_rigid_wedge_chart hdim n m c hn hm hθ₀ hθ₁
  let f := e.linearIsometryEquiv
  have hdelta (x : WedgePoint) : e x - c = f x := by
    simpa only [f, vsub_eq_sub, sub_zero, he₀] using (e.map_vsub x 0).symm
  have he (x : WedgePoint) : e x = c + f x := by
    rw [← hdelta]
    abel
  let xv := f.symm v
  have hfv : f xv = v := f.apply_symm_apply v
  have htangent_pos {y : WedgePoint} (hnzero : ⟪n, e y - c⟫_ℝ = 0)
      (hmzero : ⟪m, e y - c⟫_ℝ = 0) (hre : 0 ≤ y.fst.re) : y.fst = 0 := by
    by_contra hz
    have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hre
    have hpositive := (hchart y).1.mpr ⟨norm_pos_iff.mpr hz, by linarith⟩
    simp [hnzero, hmzero] at hpositive
  have hxfst : xv.fst = 0 := by
    rcases le_total 0 xv.fst.re with hre | hre
    · exact htangent_pos (by rw [hdelta, hfv, hnv]) (by rw [hdelta, hfv, hmv]) hre
    · have hnegRe : 0 ≤ (-xv).fst.re := by simpa using neg_nonneg.mpr hre
      have hnegative : (-xv).fst = 0 := htangent_pos
        (by rw [hdelta, map_neg, hfv, inner_neg_right, hnv, neg_zero])
        (by rw [hdelta, map_neg, hfv, inner_neg_right, hmv, neg_zero]) hnegRe
      simpa using hnegative
  have hxnorm : ‖xv‖ = 1 := by rw [← f.norm_map xv, hfv, hv]
  have hsquare : xv.snd ^ 2 = 1 := by
    simpa only [hxnorm, hxfst, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      one_pow, Real.norm_eq_abs, sq_abs] using (WithLp.prod_norm_sq_eq_of_L2 xv).symm
  let axial (t : ℝ) : WedgePoint := WithLp.toLp 2 ((0 : ℂ), t)
  have hxt : xv = axial xv.snd := by
    apply WithLp.ofLp_injective
    exact Prod.ext hxfst rfl
  have hscale (s t : ℝ) : axial (s * t) = s • axial t := by
    apply WithLp.ofLp_injective
    simp [axial, smul_eq_mul]
  rcases sq_eq_one_iff.mp hsquare with hsign | hsign
  · have haxis : f (axial 1) = v := by rwa [hxt, hsign] at hfv
    refine ⟨e, he₀, fun t => ?_, hchart⟩
    change e (axial t) = c + t • v
    have hscalePos : axial t = t • axial 1 := by simpa only [mul_one] using hscale t 1
    rw [he, hscalePos, map_smul, haxis]
  · have haxis : f (axial (-1)) = v := by rwa [hxt, hsign] at hfv
    let flip : WedgePoint ≃ₗᵢ[ℝ] WedgePoint :=
      LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℂ) (LinearIsometryEquiv.neg ℝ)
    have hflipFst (x : WedgePoint) : (flip x).fst = x.fst := rfl
    let flipped := flip.toAffineIsometryEquiv.trans e
    have hflipApply (x : WedgePoint) : flipped x = e (flip x) := rfl
    refine ⟨flipped, ?_, ?_, ?_⟩
    · change e (flip 0) = c
      rw [map_zero, he₀]
    · intro t
      change e (axial (-t)) = c + t • v
      have hscaleNeg : axial (-t) = t • axial (-1) := by simpa only [mul_neg_one] using hscale t (-1)
      rw [he, hscaleNeg, map_smul, haxis]
    · intro x
      simpa only [hflipApply, hflipFst] using hchart (flip x)

end ABG4.Rellich
