module

public import ABG4.RellichR42CoreEntropy
public import ABG4.RellichR42FourierDecay

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

private def siteXZ : (Phase × ℝ) →L[ℝ] (Ambient 2 × ℝ) :=
  (rellichHorizontalPoint.comp (ContinuousLinearMap.fst ℝ Phase ℝ)).prod
    (ContinuousLinearMap.snd ℝ Phase ℝ)

private def siteToSpace : (Phase × ℝ) →L[ℝ] Space :=
  (r42Plate.comp (rellichHorizontalPoint.comp (ContinuousLinearMap.fst ℝ Phase ℝ))) +
    (ContinuousLinearMap.snd ℝ Phase ℝ).smulRight r42Normal

private theorem siteToSpace_apply (w : Phase × ℝ) :
    siteToSpace w = r42TracePoint (rellichHorizontalPoint w.1) w.2 := rfl

private theorem siteToSpace_cartesian : (siteToSpace : Phase × ℝ → Space) = rellichCartesianPoint := by
  funext w
  rw [siteToSpace_apply]
  exact r42TracePoint_cartesian w.1 w.2

private theorem siteXZ_axis_bound (i : Fin 3) : ‖siteXZ (cartAxis i)‖ ≤ 1 := by
  apply norm_prod_le_iff.mpr
  fin_cases i
  · refine ⟨?_, by norm_num [siteXZ, cartAxis]⟩
    have h : rellichHorizontalPoint (1,0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      rw [rellichHorizontalPoint_apply, EuclideanSpace.basisFun_apply]
      ext k
      fin_cases k <;> rfl
    change ‖rellichHorizontalPoint (1,0)‖ ≤ 1
    rw [h, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one]
  · refine ⟨?_, by norm_num [siteXZ, cartAxis]⟩
    have h : rellichHorizontalPoint (0,1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      rw [rellichHorizontalPoint_apply, EuclideanSpace.basisFun_apply]
      ext k
      fin_cases k <;> rfl
    change ‖rellichHorizontalPoint (0,1)‖ ≤ 1
    rw [h, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one]
  · constructor
    · change ‖rellichHorizontalPoint 0‖ ≤ 1
      simpa only [map_zero, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
    · change ‖(1 : ℝ)‖ ≤ 1
      simp

/-- The model vector uses the actual smooth tapered field gradient at its
smooth zero and the actual normalized old normal derivative. -/
def r42ModelFluxVectorOf (U : Space → ℝ)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (p : Phase) : Space :=
  let a := r42Alpha U (rellichHorizontalPoint p)
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let z := taperRoot d (rellichHorizontalPoint p)
  cartDerivativeVector (a • fderiv ℝ F (p,z))

def r42ModelFluxVector (D : Set Space) (o : Space) (t lam : ℝ)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (p : Phase) : Space :=
  let a := r42Alpha (r42OddOld D o t lam) (rellichHorizontalPoint p)
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let z := taperRoot d (rellichHorizontalPoint p)
  cartDerivativeVector (a • fderiv ℝ F (p,z))

private theorem norm_r42_core_horizontal {x : Ambient 2}
    (hx : |x 0| ≤ core) (hy : |x 1| ≤ core) :
    ‖r42Plate x‖ ≤ (355 / 1000 : ℝ) := by
  rw [r42Plate_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have ha (u : ℝ) (hu : |u| ≤ core) : u^2 ≤ (1/4 : ℝ)^2 := by
    rw [← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2
    simpa [core, Certificate.a] using hu
  linarith only [ha _ hx, ha _ hy]

private theorem r42_core_scaledPoint_affine (w : Phase × ℝ) :
    scaledPoint (rellichHorizontalPoint w.1) w.2 =
      (2 : ℝ) • r42Normal + epsilon⁻¹ • siteToSpace w := by
  rw [show siteToSpace w = rellichCartesianPoint w from congrFun siteToSpace_cartesian w]
  ext i
  fin_cases i <;>
    simp [scaledPoint, r42Normal, rellichCartesianPoint, rellichHorizontalPoint_apply,
      EuclideanSpace.basisFun_apply, div_eq_mul_inv, mul_comm, add_comm]

private theorem r42_core_tapered_fderiv {p : Phase} (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) (z : ℝ) :
    fderiv ℝ (fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2) (p,z) =
      (fderiv ℝ physicalG (scaledPoint (rellichHorizontalPoint p) z)).comp siteToSpace := by
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let S := fun w : Phase × ℝ ↦ scaledPoint (rellichHorizontalPoint w.1) w.2
  let y := S (p,z)
  have hCont (i : Fin 2) : Continuous (fun w : Phase × ℝ ↦ |(rellichHorizontalPoint w.1) i|) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
      (rellichHorizontalPoint.continuous.comp continuous_fst)).abs
  have hc (i : Fin 2) (hi : |(rellichHorizontalPoint p) i| < core) :
      ∀ᶠ w : Phase × ℝ in 𝓝 (p,z), |(rellichHorizontalPoint w.1) i| < core :=
    (hCont i).continuousAt.eventually_lt continuousAt_const hi
  have hG : F =ᶠ[𝓝 (p,z)] (fun w ↦ epsilon * physicalG (S w)) := by
    filter_upwards [hc 0 hx, hc 1 hy] with w hxw hyw
    simp only [F, field, cutoff_eq_one hxw.le hyw.le, one_mul, scaledG, S]
    ring
  have hS : HasFDerivAt S (epsilon⁻¹ • siteToSpace) (p,z) := by
    simp only [S, r42_core_scaledPoint_affine]
    exact ((epsilon⁻¹ • siteToSpace).hasFDerivAt (x := (p,z))).const_add _
  have hD : DifferentiableAt ℝ physicalG y :=
    (physicalG_harmonic y (mem_univ _)).1.differentiableAt (by norm_num)
  have h := ((hD.hasFDerivAt.comp (p,z) hS).const_mul epsilon).congr_of_eventuallyEq hG
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change epsilon * (fderiv ℝ physicalG y) (epsilon⁻¹ • siteToSpace v) =
    (fderiv ℝ physicalG y) (siteToSpace v)
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ epsilon_pos.ne', one_mul]

private theorem r42_modelVector_core_of_old {U : Space → ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) :
    r42ModelFluxVectorOf U d p =
      r42Alpha U (rellichHorizontalPoint p) •
        ∇ physicalG (scaledPoint (rellichHorizontalPoint p) (lowerRoot T (rellichHorizontalPoint p))) := by
  let x := rellichHorizontalPoint p
  let y := scaledPoint x (lowerRoot T x)
  have hAxis (i : Fin 3) : siteToSpace (cartAxis i) = EuclideanSpace.single i 1 := by
    rw [show siteToSpace (cartAxis i) = rellichCartesianPoint (cartAxis i) from
      congrFun siteToSpace_cartesian _]
    fin_cases i <;> ext k <;> fin_cases k <;> rfl
  unfold r42ModelFluxVectorOf
  dsimp only
  rw [taperRoot_core d hx.le hy.le, r42_core_tapered_fderiv hx hy]
  ext i
  change r42Alpha U x * fderiv ℝ physicalG y (siteToSpace (cartAxis i)) =
    r42Alpha U x * (∇ physicalG y) i
  rw [hAxis]
  congr 1
  symm
  simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    using (inner_gradient_left (f := physicalG) (x := y) (y := EuclideanSpace.single i 1))


private theorem r42_modelVector_core {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) :
    r42ModelFluxVector D o t lam d p =
      r42Alpha (r42OddOld D o t lam) (rellichHorizontalPoint p) •
        ∇ physicalG (scaledPoint (rellichHorizontalPoint p) (lowerRoot T (rellichHorizontalPoint p))) :=
  r42_modelVector_core_of_old d hx hy

/-- On the strict core the model norm is exactly the old normalized coefficient
times the actual R42 Fourier norm, with reciprocal phase and root height. -/
theorem r42_smooth_core_model_norm_eq_of_old {U : Space → ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) :
    let x := rellichHorizontalPoint p
    ‖r42ModelFluxVectorOf U d p‖ =
      |r42Alpha U x| * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x))) := by
  let x := rellichHorizontalPoint p
  let y := scaledPoint x (lowerRoot T x)
  have hp : phase y = scaledPhase x := rfl
  have hz : y 2 = T (scaledPhase x) := lowerRoot_unscale T x
  change ‖r42ModelFluxVectorOf U d p‖ =
    |r42Alpha U x| * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x)))
  rw [r42_modelVector_core_of_old d hx hy, norm_smul, Real.norm_eq_abs]
  have hQ : Q (scaledPhase x) (T (scaledPhase x)) = ‖∇ physicalG y‖^2 := by
    simpa only [hp, hz] using Q_eq_physical_gradient y
  rw [hQ, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]


theorem r42_smooth_core_model_norm_eq {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) :
    let x := rellichHorizontalPoint p
    ‖r42ModelFluxVector D o t lam d p‖ =
      |r42Alpha (r42OddOld D o t lam) x| * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x))) :=
  r42_smooth_core_model_norm_eq_of_old d hx hy

/-- The actual tapered model norm on the strict periodic core lies in the
fixed scalar entropy range. The quantitative vertical datum is the same
one used for the rounded interpolation and physical model-gradient bounds. -/
theorem r42_smooth_core_model_norm_bounds
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) {p : Phase}
    (hx : |(rellichHorizontalPoint p) 0| < core)
    (hy : |(rellichHorizontalPoint p) 1| < core) :
    ‖r42ModelFluxVector D o t lam d p‖ ∈ Icc (1/128) 2048 := by
  let x := rellichHorizontalPoint p
  let y := scaledPoint x (lowerRoot T x)
  let a := r42Alpha (r42OddOld D o t lam) x
  have ha : a ∈ Icc (1/16) 128 :=
    r42Alpha_bounds hD hUpper hLower hCont ht hlam hOldGeometry hRight
      (norm_r42_core_horizontal hx.le hy.le)
  have hp : phase y = scaledPhase x := rfl
  have hz : y 2 = T (scaledPhase x) := lowerRoot_unscale T x
  have hVert : (1/8 : ℝ) ≤ vertical (scaledPhase x) (T (scaledPhase x)) := by
    have h := hVertical x
    rw [taperRoot_core d hx.le hy.le, fieldVertical, cutoff_eq_one hx.le hy.le,
      lowerRoot_unscale] at h
    linarith
  have hLow : (1/8 : ℝ) ≤ Real.sqrt (Q (scaledPhase x) (T (scaledPhase x))) := by
    have hQ : (1/8 : ℝ)^2 ≤ Q (scaledPhase x) (T (scaledPhase x)) := by
      unfold Q
      nlinarith only [hVert, sq_nonneg (phaseU (scaledPhase x) (T (scaledPhase x)) -
        phaseV (scaledPhase x) (T (scaledPhase x))/2),
        sq_nonneg (phaseV (scaledPhase x) (T (scaledPhase x)))]
    exact (Real.le_sqrt (by norm_num) (le_trans (sq_nonneg _) hQ)).2 hQ
  have hUp : ‖∇ physicalG y‖ ≤ 10 := by
    calc
      _ = ‖fderiv ℝ physicalG y‖ := by rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      _ ≤ 10 := physicalG_fderiv_norm_le_ten y (by rw [hz]; exact (d.height (scaledPhase x)).1)
  constructor
  · rw [r42_smooth_core_model_norm_eq d hx hy, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/16).trans ha.1)]
    calc
      _ = (1/16 : ℝ) * (1/8 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul ha.1 hLow (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1/16).trans ha.1)
  · rw [r42_modelVector_core d hx hy, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/16).trans ha.1)]
    calc
      _ ≤ (128 : ℝ) * 10 := mul_le_mul ha.2 hUp (norm_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num

#print axioms r42_smooth_core_model_norm_eq
#print axioms r42_smooth_core_model_norm_eq_of_old
#print axioms r42_smooth_core_model_norm_bounds

/-- Pointwise physical model-gradient error on the literal rounded bottom. -/
theorem r42_comparison_gradient_model_error_of_old {U : Space → ℝ}
    (hZ : ∀ x, U (r42Plate x) = 0)
    (hReg : ∀ y, ‖y‖ ≤ 47/100 → ContDiffAt ℝ 3 U y ∧
      ‖iteratedFDeriv ℝ 2 U y‖ ≤ (2:ℝ)^24 ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ (2:ℝ)^28)
    (hAlpha : ∀ x, ‖r42Plate x‖ ≤ 47/100 → |r42Alpha U x| ≤ 128)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) (p : Phase)
    (hR : ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100) :
    let w : Phase × ℝ := (p,(profile d).height (rellichHorizontalPoint p))
    DifferentiableAt ℝ (r42ComparisonFieldOf U ∘ rellichCartesianPoint) w ∧
    ‖cartDerivativeVector (fderiv ℝ (r42ComparisonFieldOf U ∘ rellichCartesianPoint) w) -
      r42ModelFluxVectorOf U d p‖ ≤
      (2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2 := by
  let x := rellichHorizontalPoint p
  let z := (profile d).height x
  let r := taperRoot d x
  let w : Phase × ℝ := (p,z)
  let y := r42TracePoint x z
  let α := r42Alpha U
  let A := α ∘ (rellichHorizontalPoint.comp (ContinuousLinearMap.fst ℝ Phase ℝ))
  let Z := ContinuousLinearMap.snd ℝ Phase ℝ
  let old := U ∘ siteToSpace
  let F₀ := fun s : Ambient 2 × ℝ ↦ field s.1 s.2
  let F := F₀ ∘ siteXZ
  let C := r42ComparisonFieldOf U ∘ rellichCartesianPoint
  have hDepth := profile_height_depth d x
  have hR' : ‖y‖ ≤ 47/100 := by
    change ‖r42TracePoint (rellichHorizontalPoint p) z‖ ≤ _
    simpa only [r42TracePoint_cartesian] using hR
  have hP : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := z) (by simp)).trans hR'
  have hAD := (r42Alpha_fderiv_norm_le (hReg _ hP).1).trans (hReg _ hP).2.1
  have hA := hAlpha x hP
  obtain ⟨_, hX, hN⟩ := r42_trace_taylor_of_derivative_bounds hZ hReg hR'
  have hdU : DifferentiableAt ℝ U y := (hReg y hR').1.differentiableAt (by norm_num)
  have hα : DifferentiableAt ℝ α x := by
    have hd := (hReg _ hP).1.fderiv_right (m := 1) (by norm_num)
    exact ((hd.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hAd : DifferentiableAt ℝ A w :=
    hα.comp w (rellichHorizontalPoint.comp (ContinuousLinearMap.fst ℝ Phase ℝ)).differentiableAt
  have hod : DifferentiableAt ℝ old w := hdU.comp w siteToSpace.differentiableAt
  have hFd (u : Phase × ℝ) : DifferentiableAt ℝ F u :=
    (field_contDiff.differentiable (by norm_num) (siteXZ u)).comp u siteXZ.differentiableAt
  have hSplit : C = old + A*(F - Z) := by
    funext s
    have he := siteToSpace_apply s
    change r42ComparisonFieldOf U (rellichCartesianPoint s) =
      U (siteToSpace s) + α (rellichHorizontalPoint s.1) *
        (field (rellichHorizontalPoint s.1) s.2 - s.2)
    rw [← siteToSpace_cartesian, he]
    simp only [r42ComparisonFieldOf,r42TaperedAlpha,r42B,r42TracePoint_horizontal,r42TracePoint_normal,field]
    ring
  have hDiff : fderiv ℝ C w =
      fderiv ℝ old w + (α x • (fderiv ℝ F w - Z) + (field x z-z) • fderiv ℝ A w) := by
    rw [hSplit, fderiv_add hod (hAd.mul ((hFd w).sub Z.differentiableAt)),
      fderiv_mul hAd ((hFd w).sub Z.differentiableAt),
      fderiv_sub (hFd w) Z.differentiableAt, Z.fderiv]
    rfl
  have hSz : |z| ≤ 2*epsilon := by
    rw [abs_of_nonpos hDepth.2]
    linarith only [hDepth.1]
  have hField : |field x z-z| ≤ 6 * epsilon := by
    unfold field
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (cutoff_bounds x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_bounds x).2).trans
      (scaledG_sub_height_bound x hDepth.1)
  have hVert := r42_field_fderiv_vertical_lipschitz x (taperRoot_depth d x).1 hDepth.1
  have hInterp := r42_taperedProfile_height_error d hT hSlope hVertical x
  let G0 := α x • fderiv ℝ F (p,r)
  let L := fderiv ℝ C w - G0
  have hCoord (i : Fin 3) : |L (cartAxis i)| ≤ (2 : ℝ)^31 * epsilon := by
    let q := cartAxis i
    let v := siteXZ q
    let Dα := fderiv ℝ α x
    have hNv := norm_prod_le_iff.mp (siteXZ_axis_bound i)
    have h1 : ‖v.1‖ ≤ 1 := hNv.1
    have h2 : |v.2| ≤ 1 := by simpa only [← Real.norm_eq_abs] using hNv.2
    have heA : fderiv ℝ A w q = Dα v.1 := by
      let X := rellichHorizontalPoint.comp (ContinuousLinearMap.fst ℝ Phase ℝ)
      rw [fderiv_comp w hα X.differentiableAt, X.fderiv]
      rfl
    have heO : fderiv ℝ old w q =
        fderiv ℝ U y (r42Plate v.1) + v.2 * fderiv ℝ U y r42Normal := by
      rw [fderiv_comp w hdU siteToSpace.differentiableAt, siteToSpace.fderiv]
      change fderiv ℝ U y (r42Plate v.1 + v.2 • r42Normal) = _
      rw [map_add,map_smul,smul_eq_mul]
    have heF : fderiv ℝ F w q - fderiv ℝ F (p,r) q =
        (fderiv ℝ F₀ (x,z) - fderiv ℝ F₀ (x,r)) v := by
      rw [fderiv_comp w (field_contDiff.differentiable (by norm_num) (siteXZ w)) siteXZ.differentiableAt,
        fderiv_comp (p,r) (field_contDiff.differentiable (by norm_num) (siteXZ (p,r))) siteXZ.differentiableAt,
        siteXZ.fderiv, siteXZ.fderiv]
      rfl
    have hαv : |Dα v.1| ≤ (2 : ℝ)^24 := by
      rw [← Real.norm_eq_abs]
      exact (Dα.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hAD)
    let e₁ := fderiv ℝ U y (r42Plate v.1) - z * Dα v.1
    let e₂ := v.2 * (fderiv ℝ U y r42Normal - α x)
    let e₃ := field x z * Dα v.1
    let e₄ := α x * ((fderiv ℝ F₀ (x,z) - fderiv ℝ F₀ (x,r)) v)
    have hE₁ : |e₁| ≤ (2 : ℝ)^28 * |z|^2 := by
      rw [← Real.norm_eq_abs]
      change ‖(((fderiv ℝ U y).comp r42Plate - z • Dα) v.1)‖ ≤ _
      exact (((fderiv ℝ U y).comp r42Plate - z • Dα).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hX)
    have hE₂ : |e₂| ≤ (2 : ℝ)^24 * |z| := by
      dsimp only [e₂]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans hN
    have hFval : |field x z| ≤ 8 * epsilon := by
      have hb := abs_add_le (field x z-z) z
      have hh : field x z-z+z = field x z := sub_add_cancel _ _
      rw [hh] at hb
      linarith only [hb, hField, hSz]
    have hE₃ : |e₃| ≤ (8 * epsilon) * (2 : ℝ)^24 := by
      dsimp only [e₃]
      rw [abs_mul]
      exact mul_le_mul hFval hαv (abs_nonneg _) (mul_nonneg (by norm_num) epsilon_pos.le)
    have hE₄ : |e₄| ≤ (128 : ℝ) * (((2 : ℝ)^10/epsilon) * |z-r|) := by
      have hev : |(fderiv ℝ F₀ (x,z) - fderiv ℝ F₀ (x,r)) v| ≤
          ((2 : ℝ)^10/epsilon) * |z-r| := by
        rw [← Real.norm_eq_abs]
        exact (((fderiv ℝ F₀ (x,z) - fderiv ℝ F₀ (x,r))).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (siteXZ_axis_bound i)).trans hVert)
      dsimp only [e₄]
      rw [abs_mul]
      exact mul_le_mul hA hev (abs_nonneg _) (by norm_num)
    have hel : L q = e₁+e₂+e₃+e₄ := by
      dsimp only [L, G0]
      rw [hDiff]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, heO, heA]
      have hzq : Z q = v.2 := rfl
      rw [hzq]
      dsimp only [e₁,e₂,e₃,e₄]
      rw [← heF]
      ring
    have hE₁' := hE₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hSz 2) (by norm_num))
    have hE₂' := hE₂.trans (mul_le_mul_of_nonneg_left hSz (by norm_num))
    have hE₄' := hE₄.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInterp
      (div_nonneg (by norm_num) epsilon_pos.le)) (by norm_num))
    change |L q| ≤ _
    rw [hel]
    have he12 := abs_add_le e₁ e₂
    have he123 := abs_add_le (e₁+e₂) e₃
    have he1234 := abs_add_le (e₁+e₂+e₃) e₄
    have hSum : |e₁+e₂+e₃+e₄| ≤ |e₁|+|e₂|+|e₃|+|e₄| := by
      linarith only [he12, he123, he1234]
    exact hSum.trans ((add_le_add (add_le_add (add_le_add hE₁' hE₂') hE₃) hE₄').trans
      (by norm_num [epsilon, Certificate.eps, Certificate.delta]))

  have hdC : DifferentiableAt ℝ C w := by
    rw [hSplit]
    exact hod.add (hAd.mul ((hFd w).sub Z.differentiableAt))
  refine ⟨hdC,?_⟩
  change ‖cartDerivativeVector (fderiv ℝ C w) - cartDerivativeVector G0‖ ≤ _
  rw [← cartDerivativeVector_sub]
  have hS : ‖cartDerivativeVector L‖ ≤ 2 * ((2 : ℝ)^31 * epsilon) := by
    have hconst : 0 ≤ (2 : ℝ)^31 * epsilon := mul_nonneg (by norm_num) epsilon_pos.le
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hconst)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (L (cartAxis 0))^2 + (L (cartAxis 1))^2 + (L (cartAxis 2))^2 ≤ _
    have hSq (i : Fin 3) := pow_le_pow_left₀ (abs_nonneg _) (hCoord i) 2
    nlinarith only [show (L (cartAxis 0))^2 ≤ _ by simpa only [sq_abs] using hSq 0,
      show (L (cartAxis 1))^2 ≤ _ by simpa only [sq_abs] using hSq 1,
      show (L (cartAxis 2))^2 ≤ _ by simpa only [sq_abs] using hSq 2, sq_nonneg ((2 : ℝ)^31 * epsilon)]
  exact hS.trans (by norm_num [epsilon, Certificate.eps, Certificate.delta])


theorem r42_comparison_gradient_model_error
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) (p : Phase)
    (hR : ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100) :
    let w : Phase × ℝ := (p,(profile d).height (rellichHorizontalPoint p))
    DifferentiableAt ℝ (r42ComparisonField D o t lam ∘ rellichCartesianPoint) w ∧
    ‖cartDerivativeVector (fderiv ℝ (r42ComparisonField D o t lam ∘ rellichCartesianPoint) w) -
      r42ModelFluxVector D o t lam d p‖ ≤
      (2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2 := by
  obtain ⟨hZ,hReg⟩ := r42_old_trace_regular hD hUpper hLower hCont ht hlam hOldGeometry hRight
  exact r42_comparison_gradient_model_error_of_old hZ hReg
    (fun _ hx ↦ r42Alpha_abs_le_at_47_100 hD hUpper hLower hCont ht hlam hOldGeometry hRight hx)
    d hT hSlope hVertical p hR

/-- Pointwise flux-defect estimate off the true seams for the actual
normalized post-site Brownian potential. The derivative is one-sided in the
closed cap, so no exterior extension of the physical potential is assumed. -/
theorem ae_r42_actual_flux_model_link
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    {O : Set (Phase × ℝ)} (hO : IsOpen O)
    (hCap : rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ r42PostSiteDomain E o t ↔
      (profile d).height (rellichHorizontalPoint w.1) < w.2)
    (hM : 0 < M)
    (hBottomRadius : ∀ p ∈ rellichSquare L,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100)
    {A : Set Phase} (hA : MeasurableSet A) (hAS : A ⊆ rellichSquare L) :
    let P := (profile d).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P L M
    let U := r42PostSitePotential E o t lam ∘ rellichCartesianPoint
    let v := r42Residual D E o t lam ∘ rellichCartesianPoint
    ∀ᵐ p ∂volume.restrict A,
      |‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ -
        ‖r42ModelFluxVector D o t lam d p‖| ≤
        Real.sqrt (cartGradSqWithin K v (p,P p)) +
        ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
  let P := (profile d).height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let U := r42PostSitePotential E o t lam ∘ rellichCartesianPoint
  let v := r42Residual D E o t lam ∘ rellichCartesianPoint
  let C := r42ComparisonField D o t lam ∘ rellichCartesianPoint
  have hv : v = U-C := by
    funext p
    simp only [v,U,C,Function.comp_apply,Pi.sub_apply,r42Residual,r42PostSitePotential,r42ComparisonField]
    ring
  have hData := r42_siteHarmonicData hE hConn (hUpper.trans hDE) hLower hContE o ht hlam
  have hLip := taperedProfile_lipschitz_one_of_rise_budget d hRise
  have hUniq : ∀ᵐ p ∂volume.restrict A, UniqueDiffWithinAt ℝ K (p,P p) :=
    ae_restrict_of_ae_restrict_of_subset hAS (ae_uniqueDiffWithinAt_rellichGraphCap
      (hLip.comp rellichHorizontalPoint.lipschitzWith)
      (fun p _ ↦ ((profile d).height_nonpos (rellichHorizontalPoint p)).trans_lt hM))
  filter_upwards [ae_restrict_mem hA, hUniq, ae_capProfile_graph_off_trueGraphSeams (profile d) A]
    with p hp hUnique hOff
  let w : Phase × ℝ := (p,P p)
  have hw : w ∈ K := ⟨hAS hp,le_rfl,((profile d).height_nonpos _).trans hM.le⟩
  have hNear : ∀ᶠ w' in 𝓝 w, w' ∈ O := hO.mem_nhds (hCap hw)
  obtain ⟨G,hG,hGerm⟩ := exists_contDiffAt_siteCorrection_eqOn_cap hData
    (G := fun _ ↦ 0) contDiffAt_const hw (hNear.mono hGraph) fun _ ↦
      site_eventuallyEq_height_cartesian_affine (profile d) p
        ((graph_point_off_capProfileTrueGraphSeams_iff (profile d) p).mp hOff)
  have hGerm' : U =ᶠ[𝓝[K] w] -G := by
    filter_upwards [hGerm] with u hu
    change G u = 0 - U u at hu
    rw [Pi.neg_apply, hu, zero_sub, neg_neg]
  have hu : DifferentiableWithinAt ℝ U K w :=
    (hG.differentiableAt (by norm_num)).neg.differentiableWithinAt.congr_of_eventuallyEq_of_mem hGerm' hw
  obtain ⟨hc,hcError⟩ := r42_comparison_gradient_model_error hD hUpper
    (fun y hy ↦ hLower y (hDE hy)) hContD ht hlam hOldGeometry hRight
    d hT hRootSlope hRootVertical p (hBottomRadius p (hAS hp))
  change |‖cartDerivativeVector (fderivWithin ℝ U K w)‖ - ‖r42ModelFluxVector D o t lam d p‖| ≤
    Real.sqrt (cartGradSqWithin K v w) +
    ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2)
  rw [hv]
  exact r42_flux_error_of_one_sided_gradients hUnique hu hc hcError

#print axioms ae_r42_actual_flux_model_link

#print axioms r42_comparison_gradient_model_error

end
end ABG4.Periodic
