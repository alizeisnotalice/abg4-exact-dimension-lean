module

public import ABG4.RellichR42CenteredFlux
public import ABG4.PhysicalEdgeStrip

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.TaperedGenerator Filter Harmonic MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

def r42MarkedAxisArg (u : ℝ) : ℝ :=
  ((u-3/10)^2-(1/4)^2) / ((3/10)^2-(1/4)^2)

def r42MarkedAxis (u : ℝ) : ℝ := smoothstep (r42MarkedAxisArg u)
def r42MarkedTop (z : ℝ) : ℝ := smoothstep (10*z)

/-- Width .6, centered horizontally, with height .1. The cutoff equals
one on the entire rounded bottom above the closed half-width .25 square. -/
def r42MarkedPsi (w : Phase × ℝ) : ℝ :=
  r42MarkedAxis w.1.1 * r42MarkedAxis w.1.2 * r42MarkedTop w.2

def r42MarkedShift : Phase := (-3/10,-3/10)

private theorem r42MarkedAxis_contDiff : ContDiff ℝ 2 r42MarkedAxis :=
  smoothstep_contDiff.comp (by unfold r42MarkedAxisArg; fun_prop)

private theorem r42MarkedTop_contDiff : ContDiff ℝ 2 r42MarkedTop :=
  smoothstep_contDiff.comp (by fun_prop)

theorem r42MarkedPsi_contDiff : ContDiff ℝ 1 r42MarkedPsi := by
  have h : ContDiff ℝ 2 r42MarkedPsi :=
    ((r42MarkedAxis_contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
      (r42MarkedAxis_contDiff.comp (contDiff_snd.comp contDiff_fst))).mul
      (r42MarkedTop_contDiff.comp contDiff_snd)
  exact h.of_le (by norm_num)

theorem r42MarkedPsi_bounds (w : Phase × ℝ) : 0 ≤ r42MarkedPsi w ∧ r42MarkedPsi w ≤ 1 := by
  have h₀ := smoothstep_bounds (r42MarkedAxisArg w.1.1)
  have h₁ := smoothstep_bounds (r42MarkedAxisArg w.1.2)
  have h₂ := smoothstep_bounds (10*w.2)
  have hAB : r42MarkedAxis w.1.1 * r42MarkedAxis w.1.2 ≤ 1 := by
    unfold r42MarkedAxis
    simpa only [mul_one] using mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one
  refine ⟨mul_nonneg (mul_nonneg h₀.1 h₁.1) h₂.1, ?_⟩
  unfold r42MarkedPsi r42MarkedTop
  simpa only [mul_one] using mul_le_mul hAB h₂.2 h₂.1 zero_le_one

theorem r42MarkedPsi_top (p : Phase) : r42MarkedPsi (p,1/10) = 0 := by
  unfold r42MarkedPsi r42MarkedTop
  rw [smoothstep_of_one_le (by norm_num : (1:ℝ) ≤ 10*(1/10)), mul_zero]

private theorem r42MarkedAxis_left : r42MarkedAxis 0 = 0 :=
  smoothstep_of_one_le (by norm_num [r42MarkedAxisArg])

private theorem r42MarkedAxis_right : r42MarkedAxis (3/5) = 0 :=
  smoothstep_of_one_le (by norm_num [r42MarkedAxisArg])

theorem r42MarkedPsi_side_x (y z : ℝ) :
    r42MarkedPsi ((3/5,y),z) = 0 ∧ r42MarkedPsi ((0,y),z) = 0 := by
  simp [r42MarkedPsi, r42MarkedAxis_left, r42MarkedAxis_right]

theorem r42MarkedPsi_side_y (x z : ℝ) :
    r42MarkedPsi ((x,3/5),z) = 0 ∧ r42MarkedPsi ((x,0),z) = 0 := by
  simp [r42MarkedPsi, r42MarkedAxis_left, r42MarkedAxis_right]

theorem r42MarkedPsi_equals_one {p : Phase} {z : ℝ}
    (hx : |p.1-3/10| ≤ 1/4) (hy : |p.2-3/10| ≤ 1/4) (hz : z ≤ 0) :
    r42MarkedPsi (p,z) = 1 := by
  have h (u : ℝ) (hu : |u-3/10| ≤ 1/4) : r42MarkedAxis u = 1 := by
    apply smoothstep_of_nonpos
    unfold r42MarkedAxisArg
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rw [sub_nonpos, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hu
  unfold r42MarkedPsi r42MarkedTop
  rw [h _ hx,h _ hy,smoothstep_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz)]
  norm_num

private theorem r42MarkedAxis_deriv {u : ℝ} (hu : u ∈ Icc (0:ℝ) (3/5)) :
    |deriv r42MarkedAxis u| ≤ 50 := by
  let s : ℝ := (3/10)^2-(1/4)^2
  have hs : 0 < s := by norm_num [s]
  have hq : HasDerivAt r42MarkedAxisArg (2*(u-3/10)/s) u := by
    have h := (((hasDerivAt_id u).sub_const (3/10)).pow 2).sub_const ((1/4 : ℝ)^2)
    unfold r42MarkedAxisArg
    simpa only [s, Pi.pow_apply, id_eq, show (2 : ℕ)-1=1 by decide,
      pow_one, Nat.cast_ofNat, mul_one] using h.div_const s
  have hm := ((smoothstep_contDiff.differentiable (by norm_num) (r42MarkedAxisArg u)).hasDerivAt.comp u hq).deriv
  change deriv r42MarkedAxis u = _ at hm
  rw [hm, abs_mul, abs_div, abs_of_pos hs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hu' : |u-3/10| ≤ (3/10:ℝ) := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  calc
    _ ≤ (15/8) * (2*(3/10)/s) := mul_le_mul (smoothstep_deriv_bound _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by norm_num)) hs.le)
      (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [s]

private theorem r42MarkedTop_deriv (z : ℝ) : |deriv r42MarkedTop z| ≤ 50 := by
  have hz : HasDerivAt (fun z : ℝ ↦ 10*z) 10 z := by
    simpa using (hasDerivAt_id z).const_mul 10
  have hm := ((smoothstep_contDiff.differentiable (by norm_num) (10*z)).hasDerivAt.comp z hz).deriv
  change deriv r42MarkedTop z = _ at hm
  rw [hm, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
  exact (mul_le_mul_of_nonneg_right (smoothstep_deriv_bound _) (by norm_num)).trans (by norm_num)

theorem r42MarkedPsi_gradient {w : Phase × ℝ} (hw : w.1 ∈ rellichSquare (3/5)) :
    Real.sqrt (cartGradSq r42MarkedPsi w) ≤ 512 := by
  let X : (Phase × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)
  let Y : (Phase × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)
  let Z : (Phase × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Phase ℝ
  let A : Phase × ℝ → ℝ := r42MarkedAxis ∘ X
  let B : Phase × ℝ → ℝ := r42MarkedAxis ∘ Y
  let C : Phase × ℝ → ℝ := r42MarkedTop ∘ Z
  have hA : HasFDerivAt A (deriv r42MarkedAxis (X w) • X) w :=
    (r42MarkedAxis_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w X.hasFDerivAt
  have hB : HasFDerivAt B (deriv r42MarkedAxis (Y w) • Y) w :=
    (r42MarkedAxis_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w Y.hasFDerivAt
  have hC : HasFDerivAt C (deriv r42MarkedTop (Z w) • Z) w :=
    (r42MarkedTop_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w Z.hasFDerivAt
  have hP : r42MarkedPsi = fun w ↦ A w * B w * C w := rfl
  have h0 : X w ∈ Icc (0:ℝ) (3/5) := ⟨hw.1.1,hw.2.1⟩
  have h1 : Y w ∈ Icc (0:ℝ) (3/5) := ⟨hw.1.2,hw.2.2⟩
  have hAxis (i : Fin 3) : |X (cartAxis i)| ≤ 1 ∧ |Y (cartAxis i)| ≤ 1 ∧ |Z (cartAxis i)| ≤ 1 := by
    fin_cases i <;> norm_num [X,Y,Z,cartAxis]
  have hAct (i : Fin 3) : |cartPartial r42MarkedPsi i w| ≤ 150 := by
    have ha := mul_le_mul (r42MarkedAxis_deriv h0) (hAxis i).1 (abs_nonneg _) (by norm_num)
    have hb := mul_le_mul (r42MarkedAxis_deriv h1) (hAxis i).2.1 (abs_nonneg _) (by norm_num)
    have hc := mul_le_mul (r42MarkedTop_deriv (Z w)) (hAxis i).2.2 (abs_nonneg _) (by norm_num)
    rw [cartPartial, hP]
    change |fderiv ℝ (A*B*C) w (cartAxis i)| ≤ _
    rw [((hA.mul hB).mul hC).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [abs_le]
    have hA₀ : 0 ≤ A w := (smoothstep_bounds _).1
    have hB₀ : 0 ≤ B w := (smoothstep_bounds _).1
    have hC₀ : 0 ≤ C w := (smoothstep_bounds _).1
    have hA₁ : A w ≤ 1 := (smoothstep_bounds _).2
    have hB₁ : B w ≤ 1 := (smoothstep_bounds _).2
    have hC₁ : C w ≤ 1 := (smoothstep_bounds _).2
    have ht₁ : |A w*B w*(deriv r42MarkedTop (Z w)*Z (cartAxis i))| ≤ 50 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hA₀ hB₀), abs_mul]
      have hAB : A w*B w ≤ 1 := by simpa only [mul_one] using mul_le_mul hA₁ hB₁ hB₀ zero_le_one
      exact (mul_le_mul hAB hc (by positivity) zero_le_one).trans_eq (by norm_num)
    have ht₂ : |C w*(A w*(deriv r42MarkedAxis (Y w)*Y (cartAxis i))+
        B w*(deriv r42MarkedAxis (X w)*X (cartAxis i)))| ≤ 100 := by
      rw [abs_mul, abs_of_nonneg hC₀]
      have hsum := abs_add_le (A w*(deriv r42MarkedAxis (Y w)*Y (cartAxis i)))
        (B w*(deriv r42MarkedAxis (X w)*X (cartAxis i)))
      rw [abs_mul (A w),abs_mul (B w),abs_of_nonneg hA₀,abs_of_nonneg hB₀,
        abs_mul,abs_mul] at hsum
      have hsum' := hsum.trans (add_le_add (mul_le_mul hA₁ hb (by positivity) zero_le_one)
        (mul_le_mul hB₁ ha (by positivity) zero_le_one))
      exact (mul_le_mul hC₁ hsum' (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    have ht := abs_add_le (A w*B w*(deriv r42MarkedTop (Z w)*Z (cartAxis i)))
      (C w*(A w*(deriv r42MarkedAxis (Y w)*Y (cartAxis i))+
        B w*(deriv r42MarkedAxis (X w)*X (cartAxis i))))
    exact abs_le.mp (ht.trans ((add_le_add ht₁ ht₂).trans (by norm_num)))
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 512)).mpr
  have hSq (i : Fin 3) : (cartPartial r42MarkedPsi i w)^2 ≤ (150:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hAct i)
  simp only [cartGradSq, Fin.sum_univ_three]
  linarith only [hSq 0,hSq 1,hSq 2]

theorem r42MarkedCap_area : volume.real (rellichSquare (3/5)) ≤ 1 := by
  rw [rellichSquare,Icc_prod_eq,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem r42MarkedCap_radius {T : Phase → ℝ} (d : PeriodicGraphData T) {w : Phase × ℝ}
    (hw : w ∈ rellichGraphCap
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) (1/10)) :
    ‖r42TranslatedCartesianChart r42MarkedShift w‖ ≤ (46/100:ℝ) := by
  have hx : |w.1.1 - 3/10| ≤ (3/10:ℝ) :=
    abs_le.mpr ⟨by linarith [hw.1.1.1],by linarith [hw.1.2.1]⟩
  have hy : |w.1.2 - 3/10| ≤ (3/10:ℝ) :=
    abs_le.mpr ⟨by linarith [hw.1.1.2],by linarith [hw.1.2.2]⟩
  have hP := (profile_height_depth d (rellichHorizontalPoint r42MarkedShift+
    rellichHorizontalPoint w.1)).1
  have hz : |w.2| ≤ (1/10:ℝ) := by
    have hwz := hw.2.1
    change (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height
      (rellichHorizontalPoint w.1) ≤ w.2 at hwz
    rw [r42TranslatedProfile_height] at hwz
    refine abs_le.mpr ⟨?_,hw.2.2⟩
    have hε : -(1/10:ℝ) ≤ -2*epsilon := by norm_num [epsilon, Certificate.eps]
    exact hε.trans (hP.trans hwz)
  rw [r42TranslatedCartesianChart_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change ((-3/10:ℝ)+w.1.1)^2+((-3/10:ℝ)+w.1.2)^2+w.2^2 ≤ _
  have hX : (w.1.1-3/10)^2 ≤ (3/10:ℝ)^2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hx
  have hY : (w.1.2-3/10)^2 ≤ (3/10:ℝ)^2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hy
  have hZ : w.2^2 ≤ (1/10:ℝ)^2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hz
  linarith only [hX,hY,hZ]

theorem r42MarkedCap_includes_core {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |p.1-3/10| ≤ 1/4) (hy : |p.2-3/10| ≤ 1/4) :
    p ∈ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42MarkedPsi := by
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  refine ⟨r42MarkedPsi_equals_one hx hy ((r42TranslatedProfile (profile d) _).height_nonpos _),
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

/-- The paper's physical projected core, expressed in the marked phase chart. -/
def r42MarkedCore : Set Phase :=
  (fun p : Phase ↦ rellichHorizontalPoint (r42MarkedShift+p)) ⁻¹'
    ABG4.PhysicalEdgeStrip.projectedCore

theorem measurableSet_r42MarkedCore : MeasurableSet r42MarkedCore :=
  ABG4.PhysicalEdgeStrip.measurableSet_projectedCore.preimage
    (rellichHorizontalPoint.continuous.comp (continuous_const.add continuous_id)).measurable

private theorem r42MarkedCore_coord {p : Phase} (hp : p ∈ r42MarkedCore) :
    |p.1-3/10| ≤ (Certificate.d:ℝ) ∧ |p.2-3/10| ≤ (Certificate.d:ℝ) := by
  let x := rellichHorizontalPoint (r42MarkedShift+p)
  have h₀ : x 0 = p.1-3/10 := by
    change (-3/10:ℝ)+p.1 = _
    ring
  have h₁ : x 1 = p.2-3/10 := by
    change (-3/10:ℝ)+p.2 = _
    ring
  have hx : x ∈ ABG4.PhysicalEdgeStrip.projectedCore := hp
  rw [← h₀,← h₁]
  exact ⟨abs_le.mpr hx.1,abs_le.mpr hx.2⟩

theorem r42MarkedCore_subset_traceWindow {T : Phase → ℝ} (d : PeriodicGraphData T) :
    r42MarkedCore ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42MarkedPsi := by
  intro p hp
  have h := r42MarkedCore_coord hp
  have hd : (Certificate.d:ℝ) ≤ 1/4 := by norm_num [Certificate.d, Certificate.a, Certificate.w]
  exact r42MarkedCap_includes_core d (h.1.trans hd) (h.2.trans hd)

set_option maxHeartbeats 1000000 in
/-- Discharge the complete marked-cap geometry for the R42 physical core
entropy comparison. The core is the actual projected core and both volume
norm estimates and the boundary error come from the centered window. -/
theorem r42_actual_marked_core_entropy
    {D E : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ y ∈ frontier D ∩ E,
      ‖y - o‖ ≤ (355/1000:ℝ)*t ∧ ABG4.ReflectedKernel.plateHeight r42Normal (y-o) = 0)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < ABG4.ReflectedKernel.plateHeight r42Normal (y - o)))
    (hDepth : ∀ y ∈ E, ‖y - o‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < ABG4.ReflectedKernel.plateHeight r42Normal (y-o))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : ABG4.Rellich.RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {new : Phase → ℝ} (hNew : AEStronglyMeasurable new (volume.restrict r42MarkedCore)) :
    let s := r42MarkedShift
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart s
    (∀ᵐ p ∂volume.restrict r42MarkedCore,
      new p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    let r := fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))
    let model := fun p ↦ ‖r42ModelFluxVector D o t lam d (s+p)‖
    let J := rellichGraphJacobian P
    let J₀ := rellichGraphJacobian r
    |∫ p in r42MarkedCore, J p*new p - J₀ p*model p| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ p in r42MarkedCore, J p*fluxEntropy (new p) - J₀ p*fluxEntropy (model p)| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  intro s P K U hNewId
  have hCore (p : Phase) (hp : p ∈ r42MarkedCore) :
      |(rellichHorizontalPoint (s+p)) 0| < core ∧ |(rellichHorizontalPoint (s+p)) 1| < core := by
    have h := r42MarkedCore_coord hp
    have hd : (Certificate.d:ℝ) < core := by norm_num [core, Certificate.d, Certificate.a, Certificate.w]
    have h₀ : (rellichHorizontalPoint (s+p)) 0 = p.1-3/10 := by
      change (-3/10:ℝ)+p.1 = _
      ring
    have h₁ : (rellichHorizontalPoint (s+p)) 1 = p.2-3/10 := by
      change (-3/10:ℝ)+p.2 = _
      ring
    rw [h₀,h₁]
    exact ⟨h.1.trans_lt hd,h.2.trans_lt hd⟩
  exact r42_actual_centered_projected_core_entropy hD hE hDE hConn hUpper hLower hContD hContE
    hGraft ht hlam hTraceGeometry hOldGeometry hDepth hRight d hT hRootSlope hRootVertical hRise
    hGraph s (by norm_num) (by norm_num) r42MarkedPsi_contDiff (fun p _ ↦ r42MarkedPsi_top p)
    r42MarkedPsi_side_x r42MarkedPsi_side_y r42MarkedCap_area measurableSet_r42MarkedCore hCore hNew
    (fun _ hw ↦ r42MarkedCap_radius d hw) (fun w _ ↦ r42MarkedPsi_bounds w)
    (fun _ hw ↦ r42MarkedPsi_gradient hw.1.1) (r42MarkedCore_subset_traceWindow d) hNewId

#print axioms r42_actual_marked_core_entropy

#print axioms r42MarkedPsi_gradient
#print axioms r42MarkedCap_radius
#print axioms r42MarkedCap_includes_core

end

end ABG4.Periodic
