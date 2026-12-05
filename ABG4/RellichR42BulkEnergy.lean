module

public import ABG4.RellichR42BulkWeak
public import ABG4.RellichR42LiftGeometry

@[expose] public section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_inner_of_memLp {μ : Measure E} {g h : E → E}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x ↦ ⟪g x, h x⟫_ℝ) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hh.toLp h)).congr
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x hx hy
  rw [hx, hy]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_lift_test {u G e ζ : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hG : DifferentiableAt ℝ G x)
    (he : DifferentiableAt ℝ e x) (hζ : DifferentiableAt ℝ ζ x) :
    (ζ x)^2 • ∇ u x + u x • ∇ (fun y ↦ (ζ y)^2) x -
        ∇ (fun y ↦ (ζ y)^2 * (G y + e y)) x =
      (ζ x)^2 • (∇ (u - G) x - ∇ e x) +
        (2 * ζ x * ((u - G) x - e x)) • ∇ ζ x := by
  apply (toDual ℝ E).injective
  simp only [map_sub, map_add, map_smul, toDual_gradient]
  have hη : DifferentiableAt ℝ (fun y ↦ ζ y ^ 2) x := hζ.pow 2
  have hg' : DifferentiableAt ℝ (fun y ↦ G y + e y) x := hG.add he
  rw [fderiv_fun_mul hη hg',
    fderiv_fun_add hG he, fderiv_sub hu hG, fderiv_fun_pow 2 hζ]
  simp only [Pi.sub_apply, Nat.add_one_sub_one, pow_one]
  simp only [smul_add, smul_sub, smul_smul, sub_smul, mul_sub]
  module

/-- The physical comparison uses a nonzero lift for its trace. After
subtracting the lift, testing the classical residual is justified by the
actual post-site zero-boundary closure and an interior smooth test. -/
theorem r42_lifted_weak_identity {D Ω : Set E} (hD : IsOpen D) (hΩ : IsOpen Ω)
    {u G e ζ : E → ℝ}
    (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (hG : ContDiff ℝ 2 G) (he : ContDiff ℝ 1 e)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω)
    (hLift : tsupport (fun x ↦ (ζ x)^2 * (G x + e x)) ⊆ D ∩ Ω)
    (hGrad : MemLp (∇ (u - G)) 2 (volume.restrict (D ∩ Ω)))
    (hLap : MemLp (Δ (u - G)) 2 (volume.restrict (D ∩ Ω))) :
    let Q := D ∩ Ω
    let v := u - G
    let q := v - e
    let X := fun x ↦ (ζ x)^2 • (∇ v x - ∇ e x) + (2 * ζ x * q x) • ∇ ζ x
    IntegrableOn (fun x ↦ ⟪∇ v x, X x⟫_ℝ) Q ∧
      (∫ x in Q, ⟪∇ v x, X x⟫_ℝ) = -(∫ x in Q, (Δ v) x * ((ζ x)^2 * q x)) := by
  let Q := D ∩ Ω
  let μ : Measure E := volume.restrict Q
  let v := u - G
  let q := v - e
  let η := fun x ↦ (ζ x)^2
  let φ := fun x ↦ η x * (G x + e x)
  let U := fun x ↦ η x * u x
  let Z := fun x ↦ η x • ∇ u x + u x • ∇ η x
  let X := fun x ↦ η x • (∇ v x - ∇ e x) + (2 * ζ x * q x) • ∇ ζ x
  have hQ : IsOpen Q := hD.inter hΩ
  have hv : ContDiffOn ℝ 2 v Q :=
    ((hu.contDiffOn.of_le (by norm_num)).sub hG.contDiffOn).mono inter_subset_left
  have hη : ContDiff ℝ 1 η := hζ.pow 2
  have hηts : tsupport η ⊆ tsupport ζ := by
    apply closure_mono
    intro x hx
    exact fun h ↦ hx (by simp [η, h])
  have hηc : HasCompactSupport η :=
    hζc.of_isClosed_subset (isClosed_tsupport _) hηts
  obtain ⟨hU, hZ, hcl⟩ := cutoff_interior_gradient_pair_closure hD hu huc huPos huD
    hη hηc (fun x ↦ sq_nonneg _) (hηts.trans hζΩ)
  have hId := weak_identity_on_interior_gradient_pair_closure hQ hv hGrad hLap hU hZ hcl
  have hφ : ContDiff ℝ 1 φ := hη.mul ((hG.of_le (by norm_num)).add he)
  have hφc : HasCompactSupport φ := hηc.mul_right (f' := fun x ↦ G x + e x)
  have hφId := weak_identity_restrict hQ hv hφ hφc hLift
  change (∫ x in Q, ⟪∇ v x, Z x⟫_ℝ) = -(∫ x in Q, (Δ v) x * U x) at hId
  have hφLp : MemLp φ 2 μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc (p := 2) (μ := volume)).mono_measure
      Measure.restrict_le_self
  have hφg : MemLp (∇ φ) 2 μ := by
    have hcont : Continuous (∇ φ) := by
      change Continuous (fun x ↦ (toDual ℝ E).symm (fderiv ℝ φ x))
      exact (toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv (by norm_num))
    have hcs : HasCompactSupport (∇ φ) := hφc.mono' fun x hx ↦ by
      by_contra h
      exact hx (gradient_zero_off_tsupport_bulk h)
    exact (hcont.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume)).mono_measure
      Measure.restrict_le_self
  have hXm : ∀ᵐ x ∂μ, Z x - ∇ φ x = X x := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact gradient_lift_test ((hu x hx.1).1.differentiableAt (by norm_num))
      (hG.differentiable (by norm_num) x) (he.differentiable (by norm_num) x)
      (hζ.differentiable (by norm_num) x)
  have hXLp : MemLp X 2 μ := (hZ.sub hφg).ae_eq hXm
  have hXInt : IntegrableOn (fun x ↦ ⟪∇ v x, X x⟫_ℝ) Q :=
    integrable_inner_of_memLp hGrad hXLp
  refine ⟨hXInt, ?_⟩
  change (∫ x in Q, ⟪∇ v x, X x⟫_ℝ) = -(∫ x in Q, (Δ v) x * (η x * q x))
  have heq (x : E) : η x * q x = U x - φ x := by
    dsimp [q,v,U,φ]
    ring
  have hl₀ : IntegrableOn (fun x ↦ ⟪∇ v x, Z x⟫_ℝ) Q :=
    integrable_inner_of_memLp hGrad hZ
  have hl₁ : IntegrableOn (fun x ↦ ⟪∇ v x, ∇ φ x⟫_ℝ) Q :=
    integrable_inner_of_memLp hGrad hφg
  have hr₀ : IntegrableOn (fun x ↦ (Δ v) x * U x) Q := hLap.integrable_mul hU
  have hr₁ : IntegrableOn (fun x ↦ (Δ v) x * φ x) Q := hLap.integrable_mul hφLp
  have hcalc : (∫ x in Q, ⟪∇ v x, X x⟫_ℝ) =
      (∫ x in Q, ⟪∇ v x, Z x⟫_ℝ) - (∫ x in Q, ⟪∇ v x, ∇ φ x⟫_ℝ) := by
    rw [← integral_sub hl₀ hl₁]
    apply integral_congr_ae
    filter_upwards [hXm] with x hx
    rw [← inner_sub_right, hx]
  rw [hcalc, hId, hφId]
  simp_rw [heq, mul_sub]
  rw [integral_sub hr₀ hr₁]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem r42_pointwise_energy
    (a b : E) (s r : ℝ) (g : E) (hs : 0 ≤ s) :
    s^2 * ‖a‖^2 ≤
      2 * (⟪a, s^2 • (a - b) + (2 * s * r) • g⟫_ℝ + s^2 * ‖b‖^2 +
        4 * r^2 * ‖g‖^2) := by
  have h₂ := abs_real_inner_le_norm a g
  have hB : ⟪a,b⟫_ℝ ≤ ‖a‖*‖b‖ := real_inner_le_norm a b
  have hG : -(r * ⟪a,g⟫_ℝ) ≤ |r| * (‖a‖*‖g‖) := by
    calc
      _ ≤ |r * ⟪a,g⟫_ℝ| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  have hB' := mul_le_mul_of_nonneg_left hB (sq_nonneg s)
  have hG' := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2 * s)
  have hS₁ := sq_nonneg (s * ‖a‖ / 2 - s * ‖b‖)
  have hS₂ := sq_nonneg (s * ‖a‖ / 2 - 2 * |r| * ‖g‖)
  have hr := sq_abs r
  have hAbs : (2 * |r| * ‖g‖)^2 = 4 * r^2 * ‖g‖^2 := by
    rw [mul_pow, mul_pow, hr]
    ring
  have hY : s^2 * ‖a‖^2 ≤
      2 * (s^2 * ‖a‖^2 - s^2 * ‖a‖ * ‖b‖ - 2 * s * |r| * (‖a‖ * ‖g‖) +
        s^2 * ‖b‖^2 + 4 * r^2 * ‖g‖^2) := by
    calc
      _ ≤ s^2 * ‖a‖^2 + 2 * ((s * ‖a‖ / 2 - s * ‖b‖)^2 +
          (s * ‖a‖ / 2 - 2 * |r| * ‖g‖)^2) := by linarith only [hS₁, hS₂]
      _ = _ := by rw [← hAbs]; ring
  have hCross := hY.trans (show _ ≤
      2 * (s^2*(‖a‖^2 - ⟪a,b⟫_ℝ) + 2*s*r*⟪a,g⟫_ℝ +
        s^2*‖b‖^2 + 4*r^2*‖g‖^2) by linarith only [hB', hG'])
  simpa only [inner_add_right, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq] using hCross

/-- Integrate the physical lifted test with the pointwise Young bounds.
The left-hand side controls energy on the window where the cutoff is one. -/
theorem r42_energy_le_of_lifted_identity {Q : Set E} (hQ : MeasurableSet Q)
    (hVfin : volume Q ≠ ⊤) (hVol : volume.real Q ≤ 1)
    {v e ζ : E → ℝ} {F B M L : ℝ}
    (hF₀ : 0 ≤ F) (hM₀ : 0 ≤ M) (hL₀ : 0 ≤ L)
    (hGrad : MemLp (∇ v) 2 (volume.restrict Q))
    (hLap : MemLp (Δ v) 2 (volume.restrict Q))
    (hE : MemLp (∇ e) 2 (volume.restrict Q))
    (hζ : ∀ x ∈ Q, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hDζ : ∀ x ∈ Q, ‖∇ ζ x‖ ≤ L)
    (hq : ∀ x ∈ Q, |v x - e x| ≤ M)
    (hζc : Continuous ζ) (hv : Continuous v) (he : Continuous e)
    (hζg : Continuous (∇ ζ))
    (hFb : (∫ x in Q, ((Δ v) x)^2) ≤ F^2)
    (hEb : (∫ x in Q, ‖∇ e x‖^2) ≤ B)
    (hId : let X := fun x ↦ (ζ x)^2 • (∇ v x - ∇ e x) +
          (2 * ζ x * (v x - e x)) • ∇ ζ x
      IntegrableOn (fun x ↦ ⟪∇ v x, X x⟫_ℝ) Q ∧
      (∫ x in Q, ⟪∇ v x, X x⟫_ℝ) =
        -(∫ x in Q, (Δ v) x * ((ζ x)^2 * (v x - e x)))) :
    IntegrableOn (fun x ↦ (ζ x)^2 * ‖∇ v x‖^2) Q ∧
      (∫ x in Q, (ζ x)^2 * ‖∇ v x‖^2) ≤ 2 * (B + 4 * M^2 * L^2 + F * M) := by
  let μ : Measure E := volume.restrict Q
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hVfin.lt_top⟩
  let q := v - e
  let X := fun x ↦ (ζ x)^2 • (∇ v x - ∇ e x) + (2 * ζ x * q x) • ∇ ζ x
  let A := fun x ↦ (ζ x)^2 * ‖∇ v x‖^2
  let C := fun x ↦ (ζ x)^2 * ‖∇ e x‖^2
  let D := fun x ↦ 4 * (q x)^2 * ‖∇ ζ x‖^2
  have hA : Integrable A μ := by
    apply (hGrad.integrable_norm_pow (p := 2) (by norm_num)).mono_nonneg
      (hζc.aestronglyMeasurable.pow _ |>.mul (hGrad.aestronglyMeasurable.norm.pow _))
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact ae_restrict_of_forall_mem hQ (fun x hx ↦
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hζ x hx).1 (hζ x hx).2))
  have hC : Integrable C μ := by
    apply (hE.integrable_norm_pow (p := 2) (by norm_num)).mono_nonneg
      (hζc.aestronglyMeasurable.pow _ |>.mul (hE.aestronglyMeasurable.norm.pow _))
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact ae_restrict_of_forall_mem hQ (fun x hx ↦
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hζ x hx).1 (hζ x hx).2))
  have hD_bound (x : E) (hx : x ∈ Q) : D x ≤ 4 * M^2 * L^2 := by
    have hm := (sq_le_sq₀ (abs_nonneg _) hM₀).2 (hq x hx)
    rw [sq_abs] at hm
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
      ((sq_le_sq₀ (norm_nonneg _) hL₀).2 (hDζ x hx)) (sq_nonneg _) (by positivity)
  have hD : Integrable D μ := by
    apply (integrable_const (4 * M^2 * L^2)).mono_nonneg
      (by unfold D q; fun_prop) (Eventually.of_forall fun x ↦ by positivity)
    exact ae_restrict_of_forall_mem hQ hD_bound
  have hCest : (∫ x, C x ∂μ) ≤ B :=
    (integral_mono_ae hC (hE.integrable_norm_pow (p := 2) (by norm_num))
      (ae_restrict_of_forall_mem hQ (fun x hx ↦
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hζ x hx).1 (hζ x hx).2)))).trans hEb
  have hDest : (∫ x, D x ∂μ) ≤ 4 * M^2 * L^2 := by
    refine (integral_mono_ae hD (integrable_const _) (ae_restrict_of_forall_mem hQ hD_bound)).trans ?_
    rw [integral_const, smul_eq_mul, measureReal_def, show μ univ = volume Q by simp [μ],
      ← measureReal_def]
    exact mul_le_of_le_one_left (by positivity) hVol
  obtain ⟨hTest, hTestEq⟩ := hId
  change Integrable (fun x ↦ ⟪∇ v x, X x⟫_ℝ) μ at hTest
  have hForceL1 : (∫ x, |(Δ v) x| ∂μ) ≤ F := by
    have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hc
      (f := fun x ↦ |(Δ v) x|) (g := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLap.norm)
      (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (p := 2) (μ := μ) (1 : ℝ)))
    simp only [mul_one, Real.rpow_two, sq_abs, one_pow, ← Real.sqrt_eq_rpow,
      integral_const, smul_eq_mul] at hh
    have hFq : Real.sqrt (∫ x, ((Δ v) x)^2 ∂μ) ≤ F := by
      simpa only [Real.sqrt_sq hF₀] using Real.sqrt_le_sqrt hFb
    have hμreal : μ.real univ = volume.real Q := by
      simp [μ, measureReal_def]
    rw [hμreal] at hh
    exact hh.trans ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hVol)).trans hFq)
  have hForce : -(∫ x, (Δ v) x * ((ζ x)^2 * q x) ∂μ) ≤ F*M := by
    have hDom : Integrable (fun x ↦ M * |(Δ v) x|) μ :=
      (hLap.norm.integrable (by norm_num)).const_mul M
    have hh := norm_integral_le_of_norm_le (f := fun x ↦ (Δ v) x * ((ζ x)^2 * q x)) hDom (ae_restrict_of_forall_mem hQ (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ζ x)), mul_comm M]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hζ x hx).1 (hζ x hx).2)).trans (hq x hx))
        (abs_nonneg _)))
    rw [integral_const_mul] at hh
    calc
      _ ≤ _ := (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact hh)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hForceL1 hM₀).trans_eq (mul_comm _ _)
  have hPoint (x : E) (hx : x ∈ Q) :
      A x ≤ 2 * (⟪∇ v x, X x⟫_ℝ + C x + D x) :=
    r42_pointwise_energy (∇ v x) (∇ e x) (ζ x) (q x) (∇ ζ x) (hζ x hx).1
  have hInt := integral_mono_ae hA (((hTest.add hC).add hD).const_mul (2 : ℝ))
    (ae_restrict_of_forall_mem hQ hPoint)
  rw [integral_const_mul] at hInt
  change (∫ x, A x ∂μ) ≤ 2 * (∫ x, (⟪∇ v x, X x⟫_ℝ + C x) + D x ∂μ) at hInt
  have hSum₁ := integral_add (μ := μ) (f := fun x ↦ ⟪∇ v x, X x⟫_ℝ) (g := C) hTest hC
  have hSum₂ := integral_add (μ := μ) (f := fun x ↦ ⟪∇ v x, X x⟫_ℝ + C x) (g := D)
    (hTest.add hC) hD
  rw [hSum₂, hSum₁] at hInt
  change (∫ x, ⟪∇ v x, X x⟫_ℝ ∂μ) = -(∫ x, (Δ v) x * ((ζ x)^2 * q x) ∂μ) at hTestEq
  rw [hTestEq] at hInt
  exact ⟨hA, hInt.trans (by linarith only [hCest, hDest, hForce])⟩

#print axioms r42_lifted_weak_identity
#print axioms r42_energy_le_of_lifted_identity

end

end ABG4.Rellich
