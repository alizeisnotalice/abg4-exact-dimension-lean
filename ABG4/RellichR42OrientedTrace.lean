module

public import ABG4.RellichR42OrientedComparison
public import ABG4.RellichR42CenteredCap

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator
open ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

theorem R42FlatOldSiteData.smooth_trace_budget {u : Space → ℝ} (data : R42FlatOldSiteData u) {P : Ambient 2 → ℝ} {x : Ambient 2}
    (hP : DifferentiableAt ℝ P x) (hDepth : P x ∈ Icc (-2 * epsilon) 0)
    (hSlope : ‖fderiv ℝ P x‖ ≤ 1) (hRadius : ‖r42TracePoint x (P x)‖ ≤ 47/100) :
    let U := r42FlatOdd u
    let g := fun q ↦ r42Alpha U q * P q - U (r42TracePoint q (P q))
    |g x| ≤ (2 : ℝ)^32 * epsilon^2 ∧
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (2 : ℝ)^33 * epsilon := by
  let U := r42FlatOdd u
  let α := r42Alpha U
  let z := P x
  let y := r42TracePoint x z
  let g := fun q ↦ α q * P q - U (r42TracePoint q (P q))
  change |g x| ≤ _ ∧ DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ _
  obtain ⟨hZ, hReg⟩ := data.trace_regular
  obtain ⟨hV, hX, hN⟩ := r42_trace_taylor_of_derivative_bounds hZ hReg hRadius
  have hR₀ : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := z) (by simp)).trans hRadius
  have hAz : DifferentiableAt ℝ α x := by
    have hd := (hReg _ hR₀).1.fderiv_right (m := 1) (by norm_num)
    exact ((hd.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hL : HasFDerivAt (fun q ↦ r42TracePoint q (P q))
      (r42Plate + (fderiv ℝ P x).smulRight r42Normal) x := by
    exact r42Plate.hasFDerivAt.add (hP.hasFDerivAt.smul_const r42Normal)
  have hSub := (hAz.hasFDerivAt.mul hP.hasFDerivAt).sub
    (((hReg _ hRadius).1.differentiableAt (by norm_num)).hasFDerivAt.comp x hL)
  have hg : DifferentiableAt ℝ g x := hSub.differentiableAt
  have hgDeriv : fderiv ℝ g x =
      -((fderiv ℝ U y).comp r42Plate - z • fderiv ℝ α x) -
        (fderiv ℝ U y r42Normal - α x) • fderiv ℝ P x := by
    rw [show fderiv ℝ g x = _ from hSub.fderiv]
    ext d
    simp only [sub_apply, neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smulRight_apply,
      map_add, map_smul, smul_eq_mul, z, y, α]
    ring
  have hDepth' : |z| ≤ 2 * epsilon := by
    rw [abs_of_nonpos hDepth.2]
    linarith only [hDepth.1]
  have hDepthSq : |z|^2 ≤ (2 * epsilon)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) epsilon_pos.le)).mpr hDepth'
  have heps : epsilon ≤ 1 := by norm_num [epsilon, Certificate.eps]
  refine ⟨?_, hg, ?_⟩
  · dsimp only [g]
    rw [abs_sub_comm]
    calc
      _ ≤ (2 : ℝ)^24 * |z|^2 := hV
      _ ≤ (2 : ℝ)^24 * (2 * epsilon)^2 := mul_le_mul_of_nonneg_left hDepthSq (by positivity)
      _ = (2 : ℝ)^26 * epsilon^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [hgDeriv]
    calc
      _ ≤ ‖-((fderiv ℝ U y).comp r42Plate - z • fderiv ℝ α x)‖ +
          ‖(fderiv ℝ U y r42Normal - α x) • fderiv ℝ P x‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ)^28 * |z|^2 + (2 : ℝ)^24 * |z| := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        exact add_le_add hX ((mul_le_of_le_one_right (abs_nonneg _) hSlope).trans hN)
      _ ≤ (2 : ℝ)^28 * (2 * epsilon)^2 + (2 : ℝ)^24 * (2 * epsilon) := by
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg epsilon, mul_le_mul_of_nonneg_left heps epsilon_pos.le]

private theorem r42FlatComparison_split (u : Space → ℝ)
    (x : Ambient 2) (z : ℝ) :
    let U := r42FlatOdd u
    r42FlatComparison u (r42TracePoint x z) =
      (U (r42TracePoint x z) - r42Alpha U x * z) + r42Alpha U x * field x z := by
  simp only [r42FlatComparison, r42TaperedAlpha, r42B, field, r42TracePoint_horizontal, r42TracePoint_normal]
  ring

theorem R42FlatOldSiteData.comparison_value_trace_budget
    {u : Space → ℝ} (data : R42FlatOldSiteData u) {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) {x : Ambient 2}
    (hRadius : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
    |r42FlatComparison u (r42TracePoint x ((profile d).height x))| ≤
      (Certificate.U₀ : ℝ) := by
  let U := r42FlatOdd u
  let z := (profile d).height x
  let r := taperRoot d x
  have hDepth := profile_height_depth d x
  have hPlate : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := z) (by simp)).trans hRadius
  have hA := data.alpha_abs_le hPlate
  obtain ⟨hZ,hReg⟩ := data.trace_regular
  have hOld := (r42_trace_taylor_of_derivative_bounds hZ hReg hRadius).1
  have hz : |z| ≤ 2 * epsilon := by
    rw [abs_of_nonpos hDepth.2]
    linarith only [hDepth.1]
  have hOld' := hOld.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by norm_num))
  have hRoot : field x r = 0 := (taperRoot_spec d x).2
  have hF := r42_field_value_vertical_lipschitz x (taperRoot_depth d x).1 hDepth.1
  change |field x z - field x r| ≤ 151 * |z - r| at hF
  rw [hRoot, sub_zero] at hF
  have hGap := r42_taperedProfile_height_error d hT hL hV x
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hGap (by norm_num))
  change |r42FlatComparison u (r42TracePoint x z)| ≤ _
  rw [r42FlatComparison_split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hOld' (mul_le_mul hA hF' (abs_nonneg _) (by norm_num))).trans
    (by norm_num [Certificate.U₀, epsilon, Certificate.eps, Certificate.delta])

private theorem r42FlatComparison_trace_fderiv_budget
    {u : Space → ℝ} (data : R42FlatOldSiteData u) {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) {x : Ambient 2}
    (hP : DifferentiableAt ℝ (profile d).height x)
    (hPnorm : ‖fderiv ℝ (profile d).height x‖ ≤ 1)
    (hInterp : ‖fderiv ℝ (profile d).height x - fderiv ℝ (taperRoot d) x‖ ≤
      12500 * (Certificate.delta : ℝ))
    (hRadius : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
    let g := fun y ↦ r42FlatComparison u (r42TracePoint y ((profile d).height y))
    DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (Certificate.U₁ : ℝ) := by
  let U := r42FlatOdd u
  let P := (profile d).height
  let α := r42Alpha U
  let g := fun y ↦ r42FlatComparison u (r42TracePoint y (P y))
  let g₀ := fun y ↦ α y * P y - U (r42TracePoint y (P y))
  let F := fun y ↦ field y (P y)
  have hDepth : P x ∈ Icc (-2 * epsilon) 0 := profile_height_depth d x
  have hSplit : g = -g₀ + α * F := by
    funext y
    change r42FlatComparison u (r42TracePoint y (P y)) = -g₀ y + α y * F y
    rw [r42FlatComparison_split]
    dsimp only [g₀, F, α, U]
    ring
  obtain ⟨_, h₀, hNorm₀⟩ := data.smooth_trace_budget hP hDepth hPnorm hRadius
  have hPlate : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := P x) (by simp)).trans hRadius
  have hA := data.alpha_abs_le hPlate
  have hReg := data.trace_regular.2 _ hPlate
  have hDA := (r42Alpha_fderiv_norm_le hReg.1).trans hReg.2.1
  have hα : DifferentiableAt ℝ α x := by
    have hd := hReg.1.fderiv_right (m := 1) (by norm_num)
    exact ((hd.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hGap := r42_taperedProfile_height_error d hT hL hV x
  obtain ⟨hVal, hF, hDer⟩ := r42_field_trace_transport d hT hP hDepth.1
    ((hL x).trans (by norm_num))
  have hVal' := hVal.trans (mul_le_mul_of_nonneg_left hGap (by norm_num))
  have hDer' := hDer.trans (add_le_add (mul_le_mul_of_nonneg_left hInterp (by norm_num))
    (mul_le_mul_of_nonneg_left hGap (div_nonneg (by norm_num) epsilon_pos.le)))
  have hg0 : DifferentiableAt ℝ g₀ x := h₀
  have hFg : DifferentiableAt ℝ F x := hF
  have hMul := hα.hasFDerivAt.mul hFg.hasFDerivAt
  have hSum := hg0.hasFDerivAt.neg.add hMul
  have hg : HasFDerivAt g
      (-fderiv ℝ g₀ x + (α x • fderiv ℝ F x + F x • fderiv ℝ α x)) x := by
    rw [hSplit]
    exact hSum
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.fderiv]
  have hNorm : ‖-fderiv ℝ g₀ x‖ ≤ (2 : ℝ)^33 * epsilon := by
    simpa only [norm_neg] using hNorm₀
  refine ((norm_add_le _ _).trans (add_le_add hNorm (norm_add_le _ _))).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hh := add_le_add
    (mul_le_mul hA hDer' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 128))
    (mul_le_mul hVal' hDA (norm_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) epsilon_pos.le) (sq_nonneg _))))
  refine (add_le_add_right hh _).trans ?_
  norm_num [Certificate.U₁, epsilon, Certificate.eps, Certificate.delta]

theorem R42FlatOldSiteData.comparison_trace_budget_on
    {u : Space → ℝ} (data : R42FlatOldSiteData u) {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    {S : Set Phase} (hS : MeasurableSet S)
    (hRadius : ∀ p ∈ S,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100) :
    ∀ᵐ p ∂volume.restrict S,
      rellichTraceGradSq ((profile d).height ∘ rellichHorizontalPoint)
        (r42FlatComparison u ∘ rellichCartesianPoint) p ≤ (Certificate.U₁ : ℝ)^2 := by
  let P := (profile d).height
  let g := fun x ↦ r42FlatComparison u (r42TracePoint x (P x))
  have hTr : rellichGraphTrace (P ∘ rellichHorizontalPoint)
      (r42FlatComparison u ∘ rellichCartesianPoint) = g ∘ rellichHorizontalPoint := by
    funext p
    exact congrArg (r42FlatComparison u) (r42TracePoint_cartesian p (P (rellichHorizontalPoint p))).symm
  filter_upwards [ae_r42_taperedProfile_fderiv_error d hT hL hV S,
    ae_restrict_mem (μ := volume) hS] with p hp hmem
  let x := rellichHorizontalPoint p
  have hSlope : ‖fderiv ℝ P x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
      (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hRad : ‖r42TracePoint x (P x)‖ ≤ 47/100 := by
    simpa only [x, r42TracePoint_cartesian] using hRadius p hmem
  obtain ⟨hg, hB⟩ := r42FlatComparison_trace_fderiv_budget data d hT hL hV hp.1 hSlope hp.2 hRad
  change rellichSlopeSq (rellichGraphTrace (P ∘ rellichHorizontalPoint)
    (r42FlatComparison u ∘ rellichCartesianPoint)) p ≤ _
  rw [hTr, rellichSlopeSq_comp_horizontalPoint p hg]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2


private theorem r42_flat_shifted_height (P : CapProfile) (s p : Phase) :
    (r42TranslatedProfile P (rellichHorizontalPoint s)).height (rellichHorizontalPoint p) =
      P.height (rellichHorizontalPoint (s+p)) := by
  rw [r42TranslatedProfile_height, map_add]

set_option maxHeartbeats 1000000 in
/-- Tangential (U_1) on an arbitrary translated cap bottom. Here the
centered comparison extension agrees in ambient germs on the entire bottom. -/
theorem R42FlatOldSiteData.shifted_trace_budget
    {u : Space → ℝ} (data : R42FlatOldSiteData u) {L : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (s : Phase)
    {G : Space → ℝ}
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u)
    (hRadius : ∀ p ∈ rellichSquare L, ‖r42TranslatedCartesianChart s
      (p,(r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height
        (rellichHorizontalPoint p))‖ ≤ 47/100) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq P (G ∘ r42TranslatedCartesianChart s) p ≤ (Certificate.U₁ : ℝ)^2 := by
  let A := (s + ·) '' rellichSquare L
  let P := (profile d).height ∘ rellichHorizontalPoint
  let Pₛ := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  let F := r42FlatComparison u
  have hA : MeasurableSet A :=
    (measurableEmbedding_addLeft s).measurableSet_image.mpr measurableSet_Icc
  have hPₛ : Pₛ = fun p ↦ P (s+p) := funext (r42_flat_shifted_height (profile d) s)
  have hR : ∀ q ∈ A, ‖rellichCartesianPoint (q,P q)‖ ≤ 47/100 := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [Pₛ, Function.comp_apply, r42_flat_shifted_height, P,
      r42TranslatedCartesianChart_apply] using hRadius p hp
  have hPre := data.comparison_trace_budget_on d hT hRootSlope hRootVertical hRise hA hR
  have hAE := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) (rellichSquare L)).quasiMeasurePreserving.ae hPre
  have hcP : Continuous Pₛ := (r42TranslatedProfile (profile d) _).continuous_height.comp
    rellichHorizontalPoint.continuous
  have hChart : Continuous (r42TranslatedCartesianChart s : Phase × ℝ → Space) := by
    rw [show (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint from
      funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hC : Continuous (fun p : Phase ↦ r42TranslatedCartesianChart s (p,Pₛ p)) :=
    hChart.comp (continuous_id.prodMk hcP)
  change ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq Pₛ (G ∘ r42TranslatedCartesianChart s) p ≤ _
  filter_upwards [hAE, ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (rellichSquare L))]
    with p hB hp
  have hE : rellichGraphTrace Pₛ (G ∘ r42TranslatedCartesianChart s) =ᶠ[𝓝 p]
      rellichGraphTrace Pₛ (F ∘ r42TranslatedCartesianChart s) :=
    hC.continuousAt.tendsto.eventually (hGerm _ (hRadius p hp))
  have he : rellichTraceGradSq Pₛ (G ∘ r42TranslatedCartesianChart s) p =
      rellichTraceGradSq Pₛ (F ∘ r42TranslatedCartesianChart s) p := by
    simp only [rellichTraceGradSq, rellichSlopeSq, hE.fderiv_eq]
  have hFshift : F ∘ (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      fun x : Phase × ℝ ↦ (F ∘ rellichCartesianPoint) ((s,0)+x) := by
    funext x
    obtain ⟨p,z⟩ := x
    simp [r42TranslatedCartesianChart_apply, Prod.mk_add_mk]
  rw [he, hPₛ, hFshift, r42_rellichTraceGradSq_shift]
  exact hB

set_option maxHeartbeats 1500000 in
/-- The centered Rellich estimate in a genuine local frame. The two
interior budgets are stated directly on the normalized window. -/
theorem r42_flat_site_rellich_trace_of_window_budgets
    {V : Set Space} {U u : Space → ℝ} {L M : ℝ}
    (data : SiteHarmonicData V U) (oldData : R42FlatOldSiteData u)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u)
    (hW : IntegrableOn (fun y ↦ ‖∇ (U - r42FlatComparison u) y‖^2)
        (V ∩ closedBall 0 (46/100:ℝ)) ∧
      (∫ y in V ∩ closedBall 0 (46/100:ℝ), ‖∇ (U - r42FlatComparison u) y‖^2) ≤ (Certificate.W : ℝ))
    (hF : (∫ y in V ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤ (Certificate.forcing : ℝ)^2)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ V ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hL : 0 ≤ L) (hM : 0 < M)
    {ψ : Phase × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hArea : volume.real (rellichSquare L) ≤ 1) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    (∀ w ∈ rellichGraphCap P L M, ‖r42TranslatedCartesianChart s w‖ ≤ 46/100) →
    (∀ w ∈ rellichGraphCap P L M, 0 ≤ ψ w ∧ ψ w ≤ 1) →
    (∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ 512) →
    let A := rellichTraceWindow P L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap P L M)
      ((U - r42FlatComparison u) ∘ r42TranslatedCartesianChart s) (p,P p)
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian P p * q p) A ∧
      (∫ p in A, rellichGraphJacobian P p * q p) ≤ (Certificate.sqrtRellich : ℝ)^2 ∧
      (∫ p in A, q p) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
  let P₀ := r42TranslatedProfile (profile d) (rellichHorizontalPoint s)
  let P := P₀.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let B := rellichActiveCap P L M ψ
  let B₀ := rellichOpenCap P L M ∩ tsupport ψ
  let A := rellichTraceWindow P L ψ
  let C := r42TranslatedCartesianChart s
  let v := (U - r42FlatComparison u) ∘ C
  let a := r42Plate (rellichHorizontalPoint s)
  let Uₛ := U ∘ (a + ·)
  let Vₛ := (a + ·) ⁻¹' V
  let O := C ⁻¹' ball 0 (469/1000:ℝ)
  let Q := V ∩ closedBall 0 (46/100:ℝ)
  let R := V ∩ ball 0 (469/1000:ℝ)
  intro _ hRadius hψBounds hψGrad
  have hcP : Continuous P := P₀.continuous_height.comp rellichHorizontalPoint.continuous
  let g := G ∘ C
  have hCart : ContDiff ℝ 2 rellichCartesianPoint := contDiff_rellichCartesianPoint.of_le (by simp)
  have hC : ContDiff ℝ 2 C := by
    rw [show (C : Phase × ℝ → Space) = (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint
      from funext (r42TranslatedCartesianChart_eq_add s)]
    exact contDiff_const.add hCart
  have hgc : ContDiff ℝ 2 g := hG.comp hC
  have hO : IsOpen O := isOpen_ball.preimage hC.continuous
  have hKO : K ⊆ O := by
    intro w hw
    change C w ∈ ball 0 (469/1000:ℝ)
    rw [mem_ball, dist_zero_right]
    exact (hRadius w hw).trans_lt (by norm_num)
  have hChart (w : Phase × ℝ) : a + rellichCartesianPoint w = C w :=
    (r42TranslatedCartesianChart_eq_add s w).symm
  have hGraph₀ (w : Phase × ℝ) (hw : w ∈ O) :
      rellichCartesianPoint w ∈ Vₛ ↔ P w.1 < w.2 := by
    obtain ⟨p,z⟩ := w
    change a + rellichCartesianPoint (p,z) ∈ V ↔ _
    rw [hChart, hGraph (C (p,z)) hw, r42TranslatedCartesianChart_apply,
      ← r42TracePoint_cartesian, r42TracePoint_horizontal, r42TracePoint_normal]
    rw [show P p = (profile d).height (rellichHorizontalPoint (s+p)) from
      r42_flat_shifted_height (profile d) s p]
  have hInterior (w : Phase × ℝ) (hw : w ∈ B₀) : C w ∈ Q := by
    have hK : w ∈ K := rellichOpenCap_subset P L M hw.1
    have hOld := hGraph₀ w (hKO hK)
    have hx := hOld.mpr hw.1.2.1
    have hx' : C w ∈ V := by
      change a + rellichCartesianPoint w ∈ V at hx
      rwa [hChart] at hx
    exact ⟨hx', by simpa only [mem_closedBall, dist_zero_right] using hRadius w hK⟩
  have hSub : Q ⊆ R := fun _ hy ↦ ⟨hy.1, closedBall_subset_ball (by norm_num) hy.2⟩
  have hTrace' := oldData.shifted_trace_budget d hT hRootSlope hRootVertical hRise s hGerm
    (fun p hp ↦ (hRadius (p,P p)
      ⟨hp,le_rfl,(P₀.height_nonpos _).trans hM.le⟩).trans (by norm_num))
  have hDiff (y : Space) (hy : y ∈ Q) : DifferentiableAt ℝ (U - r42FlatComparison u) y := by
    have hN : ‖y‖ ≤ (46/100:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.2
    exact (((data.harmonic y hy.1).1.differentiableAt (by norm_num)).sub
      (hG.differentiable (by norm_num) y)).congr_of_eventuallyEq <|
      (hGerm y (hN.trans (by norm_num))).mono (fun x hx ↦ by simp only [Pi.sub_apply, hx])
  have hWB := r42_shifted_cap_bulk_of_centered_window hcP s L M ψ hInterior hDiff hW.1 hW.2
  have hFC : Continuous (Δ G) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ (fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ
        ![stdOrthonormalBasis ℝ Space i,stdOrthonormalBasis ℝ Space i]).continuous.comp
        (hG.continuous_iteratedFDeriv (by norm_num)))
  have hFI : IntegrableOn (fun y ↦ ((Δ G) y)^2) R :=
    ((hFC.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 (469/1000 : ℝ))).mono_set
      (inter_subset_right.trans ball_subset_closedBall)
  have hFB := r42_shifted_cap_forcing_of_centered_window hcP s L M ψ hG
    (fun w hw ↦ hSub (hInterior w hw)) hFI hF
  have hMap : ContDiff ℝ 3 (fun y : Space ↦ a+y) := contDiff_const.add contDiff_id
  have hOₛ : IsOpen Vₛ := data.isOpen.preimage hMap.continuous
  have hData : SiteHarmonicData Vₛ Uₛ := by
    refine ⟨hOₛ, data.continuous.comp hMap.continuous, ?_,
      data.smooth.comp hMap.contDiffOn (mapsTo_preimage _ _),
      (fun y hy ↦ data.positive (a+y) hy), (fun y hy ↦ data.zero (a+y) hy)⟩
    intro y hy
    have hH := data.harmonic (a+y) hy
    refine ⟨hH.1.comp y (hMap.of_le (by norm_num)).contDiffAt, ?_⟩
    filter_upwards [hOₛ.mem_nhds hy] with x hx
    have hn := (data.harmonic (a+x) hx).2.eq_of_nhds
    have hLap := laplacian_comp_site_dilation (f := U) a x one_ne_zero
    change (Δ (fun x : Space ↦ U (a + x))) x = 0
    simpa only [one_smul, one_pow, one_mul, hn, Pi.zero_apply] using hLap
  have hEq (w : Phase × ℝ) (hw : w ∈ K) : siteGraphCorrection Uₛ g =ᶠ[𝓝 w] -v := by
    have hGerm' := hC.continuous.continuousAt.tendsto.eventually
      (hGerm (C w) ((hRadius w hw).trans (by norm_num)))
    filter_upwards [hGerm'] with x hx
    change G (C x) - U (a + rellichCartesianPoint x) = -(U (C x) - r42FlatComparison u (C x))
    rw [hChart, hx]
    ring
  have hBmeas : MeasurableSet B :=
    ((isCompact_rellichGraphCap hcP L M).inter_right (isClosed_tsupport ψ)).measurableSet
  have hWb' : (∫ w in B, cartGradSq (siteGraphCorrection Uₛ g) w) ≤ (Certificate.W : ℝ) := by
    refine Eq.trans_le (setIntegral_congr_fun hBmeas ?_) hWB
    intro w hw
    have hd := (hEq w hw.1).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_neg] at hd
    simp only [cartGradSq, cartPartial, hd, neg_apply, neg_sq]
    rfl
  have hW₀ : 0 ≤ (Certificate.W : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.W by decide +kernel)
  have hF₀ : 0 ≤ (Certificate.forcing : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.forcing by decide +kernel)
  have hLip := r42TranslatedProfile_lipschitz (profile d) (rellichHorizontalPoint s)
    (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hSlope := r42TranslatedProfile_slope (profile d) (rellichHorizontalPoint s)
    (taperedProfile_affineSlope_le_one_of_rise_budget d hRise)
  have hBound := capProfile_siteCorrection_R42_trace_bound_of_marked_slopes P₀
    hLip hSlope graphMollifier tendsto_rOut_graphMollifier hData
    hO hKO hGraph₀ hgc hL hM hψ hW₀ hF₀ hψTop hψx hψy hψBounds hψGrad hArea
    hTrace' hWb' hFB
  have hA : IsCompact A := isCompact_Icc.inter_left
    (isClosed_eq (hψ.continuous.comp (continuous_id.prodMk hcP)) continuous_const)
  let q := fun p : Phase ↦ cartGradSqWithin K (siteGraphCorrection Uₛ g) (p,P p)
  let q' := fun p : Phase ↦ cartGradSqWithin K v (p,P p)
  have hAE : q =ᵐ[volume.restrict A] q' := by
    filter_upwards [ae_uniqueDiffWithinAt_capProfile_traceWindow P₀ hLip hM ψ,
      ae_restrict_mem hA.measurableSet] with p hp hq
    have hw : (p,P p) ∈ K := ⟨hq.2,le_rfl,(P₀.height_nonpos _).trans hM.le⟩
    have hd := ((hEq _ hw).filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem (𝕜 := ℝ) hw
    rw [fderivWithin_neg hp] at hd
    simp only [q, q', cartGradSqWithin, hd, neg_apply, neg_sq]
    rfl
  have hWeighted : (fun p ↦ rellichGraphJacobian P p * q p) =ᵐ[volume.restrict A]
      (fun p ↦ rellichGraphJacobian P p * q' p) :=
    hAE.mono fun p hp ↦ congrArg (rellichGraphJacobian P p * ·) hp
  have hConst : 64 * ((Certificate.U₁ : ℝ)^2 + 512*(Certificate.W : ℝ) +
      2*Real.sqrt (Certificate.W : ℝ)*(Certificate.forcing : ℝ)) ≤
      (Certificate.sqrtRellich : ℝ)^2 := by
    obtain ⟨_,_,hSB,_,_,_,_,hWlt,hRlt,_⟩ := Certificate.positive_root_majorants
    have hSB' : 0 ≤ (Certificate.sqrtBulk : ℝ) := by exact_mod_cast hSB.le
    have hWlt' : (Certificate.W : ℝ) ≤ (Certificate.sqrtBulk : ℝ)^2 := by exact_mod_cast hWlt.le
    have hm := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hSB').mpr hWlt') hF₀
    have hRlt' : (Certificate.rellich : ℝ) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
      exact_mod_cast hRlt.le
    refine le_trans ?_ hRlt'
    unfold Certificate.rellich
    push_cast
    norm_num
    linarith only [hm]
  obtain ⟨hqi,hqwi,hqwb,hqb⟩ := hBound
  exact ⟨hqi.congr hAE, hqwi.congr hWeighted,
    (integral_congr_ae hWeighted).symm.trans_le (hqwb.trans hConst),
    (integral_congr_ae hAE).symm.trans_le (hqb.trans hConst)⟩

#print axioms r42_flat_site_rellich_trace_of_window_budgets
#print axioms R42FlatOldSiteData.comparison_value_trace_budget
#print axioms R42FlatOldSiteData.comparison_trace_budget_on

end

end ABG4.Periodic
