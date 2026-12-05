module

public import ABG4.RellichR42MarkedCap
public import ABG4.RellichR42RimGeometry

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.TaperedGenerator Filter Harmonic MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

def r42RimAxisArg (u : ℝ) : ℝ :=
  ((u-3/10)^2-(51/200)^2) / ((3/10)^2-(51/200)^2)

def r42RimAxis (u : ℝ) : ℝ := smoothstep (r42RimAxisArg u)
def r42RimTop (z : ℝ) : ℝ := smoothstep (10*z)

/-- Width .6, centered horizontally, with height .1. The cutoff equals
one on the entire rounded bottom above the closed half-width .255 square. -/
def r42RimPsi (w : Phase × ℝ) : ℝ :=
  r42RimAxis w.1.1 * r42RimAxis w.1.2 * r42RimTop w.2

private theorem r42RimAxis_contDiff : ContDiff ℝ 2 r42RimAxis :=
  smoothstep_contDiff.comp (by unfold r42RimAxisArg; fun_prop)

private theorem r42RimTop_contDiff : ContDiff ℝ 2 r42RimTop :=
  smoothstep_contDiff.comp (by fun_prop)

theorem r42RimPsi_contDiff : ContDiff ℝ 1 r42RimPsi := by
  have h : ContDiff ℝ 2 r42RimPsi :=
    ((r42RimAxis_contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
      (r42RimAxis_contDiff.comp (contDiff_snd.comp contDiff_fst))).mul
      (r42RimTop_contDiff.comp contDiff_snd)
  exact h.of_le (by norm_num)

theorem r42RimPsi_bounds (w : Phase × ℝ) : 0 ≤ r42RimPsi w ∧ r42RimPsi w ≤ 1 := by
  have h₀ := smoothstep_bounds (r42RimAxisArg w.1.1)
  have h₁ := smoothstep_bounds (r42RimAxisArg w.1.2)
  have h₂ := smoothstep_bounds (10*w.2)
  have hAB : r42RimAxis w.1.1 * r42RimAxis w.1.2 ≤ 1 := by
    unfold r42RimAxis
    simpa only [mul_one] using mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one
  refine ⟨mul_nonneg (mul_nonneg h₀.1 h₁.1) h₂.1, ?_⟩
  unfold r42RimPsi r42RimTop
  simpa only [mul_one] using mul_le_mul hAB h₂.2 h₂.1 zero_le_one

theorem r42RimPsi_top (p : Phase) : r42RimPsi (p,1/10) = 0 := by
  unfold r42RimPsi r42RimTop
  rw [smoothstep_of_one_le (by norm_num : (1:ℝ) ≤ 10*(1/10)), mul_zero]

private theorem r42RimAxis_left : r42RimAxis 0 = 0 :=
  smoothstep_of_one_le (by norm_num [r42RimAxisArg])

private theorem r42RimAxis_right : r42RimAxis (3/5) = 0 :=
  smoothstep_of_one_le (by norm_num [r42RimAxisArg])

theorem r42RimPsi_side_x (y z : ℝ) :
    r42RimPsi ((3/5,y),z) = 0 ∧ r42RimPsi ((0,y),z) = 0 := by
  simp [r42RimPsi, r42RimAxis_left, r42RimAxis_right]

theorem r42RimPsi_side_y (x z : ℝ) :
    r42RimPsi ((x,3/5),z) = 0 ∧ r42RimPsi ((x,0),z) = 0 := by
  simp [r42RimPsi, r42RimAxis_left, r42RimAxis_right]

theorem r42RimPsi_equals_one {p : Phase} {z : ℝ}
    (hx : |p.1-3/10| ≤ 51/200) (hy : |p.2-3/10| ≤ 51/200) (hz : z ≤ 0) :
    r42RimPsi (p,z) = 1 := by
  have h (u : ℝ) (hu : |u-3/10| ≤ 51/200) : r42RimAxis u = 1 := by
    apply smoothstep_of_nonpos
    unfold r42RimAxisArg
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rw [sub_nonpos, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hu
  unfold r42RimPsi r42RimTop
  rw [h _ hx,h _ hy,smoothstep_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz)]
  norm_num

private theorem r42RimAxis_deriv {u : ℝ} (hu : u ∈ Icc (0:ℝ) (3/5)) :
    |deriv r42RimAxis u| ≤ 50 := by
  let s : ℝ := (3/10)^2-(51/200)^2
  have hs : 0 < s := by norm_num [s]
  have hq : HasDerivAt r42RimAxisArg (2*(u-3/10)/s) u := by
    have h := (((hasDerivAt_id u).sub_const (3/10)).pow 2).sub_const ((51/200 : ℝ)^2)
    unfold r42RimAxisArg
    simpa only [s, Pi.pow_apply, id_eq, show (2 : ℕ)-1=1 by decide,
      pow_one, Nat.cast_ofNat, mul_one] using h.div_const s
  have hm := ((smoothstep_contDiff.differentiable (by norm_num) (r42RimAxisArg u)).hasDerivAt.comp u hq).deriv
  change deriv r42RimAxis u = _ at hm
  rw [hm, abs_mul, abs_div, abs_of_pos hs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hu' : |u-3/10| ≤ (3/10:ℝ) := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  calc
    _ ≤ (15/8) * (2*(3/10)/s) := mul_le_mul (smoothstep_deriv_bound _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by norm_num)) hs.le)
      (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [s]

private theorem r42RimTop_deriv (z : ℝ) : |deriv r42RimTop z| ≤ 50 := by
  have hz : HasDerivAt (fun z : ℝ ↦ 10*z) 10 z := by
    simpa using (hasDerivAt_id z).const_mul 10
  have hm := ((smoothstep_contDiff.differentiable (by norm_num) (10*z)).hasDerivAt.comp z hz).deriv
  change deriv r42RimTop z = _ at hm
  rw [hm, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
  exact (mul_le_mul_of_nonneg_right (smoothstep_deriv_bound _) (by norm_num)).trans (by norm_num)

theorem r42RimPsi_gradient {w : Phase × ℝ} (hw : w.1 ∈ rellichSquare (3/5)) :
    Real.sqrt (cartGradSq r42RimPsi w) ≤ 512 := by
  let X : (Phase × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)
  let Y : (Phase × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)
  let Z : (Phase × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Phase ℝ
  let A : Phase × ℝ → ℝ := r42RimAxis ∘ X
  let B : Phase × ℝ → ℝ := r42RimAxis ∘ Y
  let C : Phase × ℝ → ℝ := r42RimTop ∘ Z
  have hA : HasFDerivAt A (deriv r42RimAxis (X w) • X) w :=
    (r42RimAxis_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w X.hasFDerivAt
  have hB : HasFDerivAt B (deriv r42RimAxis (Y w) • Y) w :=
    (r42RimAxis_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w Y.hasFDerivAt
  have hC : HasFDerivAt C (deriv r42RimTop (Z w) • Z) w :=
    (r42RimTop_contDiff.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt w Z.hasFDerivAt
  have hP : r42RimPsi = fun w ↦ A w * B w * C w := rfl
  have h0 : X w ∈ Icc (0:ℝ) (3/5) := ⟨hw.1.1,hw.2.1⟩
  have h1 : Y w ∈ Icc (0:ℝ) (3/5) := ⟨hw.1.2,hw.2.2⟩
  have hAxis (i : Fin 3) : |X (cartAxis i)| ≤ 1 ∧ |Y (cartAxis i)| ≤ 1 ∧ |Z (cartAxis i)| ≤ 1 := by
    fin_cases i <;> norm_num [X,Y,Z,cartAxis]
  have hAct (i : Fin 3) : |cartPartial r42RimPsi i w| ≤ 150 := by
    have ha := mul_le_mul (r42RimAxis_deriv h0) (hAxis i).1 (abs_nonneg _) (by norm_num)
    have hb := mul_le_mul (r42RimAxis_deriv h1) (hAxis i).2.1 (abs_nonneg _) (by norm_num)
    have hc := mul_le_mul (r42RimTop_deriv (Z w)) (hAxis i).2.2 (abs_nonneg _) (by norm_num)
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
    have ht₁ : |A w*B w*(deriv r42RimTop (Z w)*Z (cartAxis i))| ≤ 50 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hA₀ hB₀), abs_mul]
      have hAB : A w*B w ≤ 1 := by simpa only [mul_one] using mul_le_mul hA₁ hB₁ hB₀ zero_le_one
      exact (mul_le_mul hAB hc (by positivity) zero_le_one).trans_eq (by norm_num)
    have ht₂ : |C w*(A w*(deriv r42RimAxis (Y w)*Y (cartAxis i))+
        B w*(deriv r42RimAxis (X w)*X (cartAxis i)))| ≤ 100 := by
      rw [abs_mul, abs_of_nonneg hC₀]
      have hsum := abs_add_le (A w*(deriv r42RimAxis (Y w)*Y (cartAxis i)))
        (B w*(deriv r42RimAxis (X w)*X (cartAxis i)))
      rw [abs_mul (A w),abs_mul (B w),abs_of_nonneg hA₀,abs_of_nonneg hB₀,
        abs_mul,abs_mul] at hsum
      have hsum' := hsum.trans (add_le_add (mul_le_mul hA₁ hb (by positivity) zero_le_one)
        (mul_le_mul hB₁ ha (by positivity) zero_le_one))
      exact (mul_le_mul hC₁ hsum' (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    have ht := abs_add_le (A w*B w*(deriv r42RimTop (Z w)*Z (cartAxis i)))
      (C w*(A w*(deriv r42RimAxis (Y w)*Y (cartAxis i))+
        B w*(deriv r42RimAxis (X w)*X (cartAxis i))))
    exact abs_le.mp (ht.trans ((add_le_add ht₁ ht₂).trans (by norm_num)))
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 512)).mpr
  have hSq (i : Fin 3) : (cartPartial r42RimPsi i w)^2 ≤ (150:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hAct i)
  simp only [cartGradSq, Fin.sum_univ_three]
  linarith only [hSq 0,hSq 1,hSq 2]

theorem r42RimCap_includes_plateau {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hx : |p.1-3/10| ≤ 51/200) (hy : |p.2-3/10| ≤ 51/200) :
    p ∈ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi := by
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  refine ⟨r42RimPsi_equals_one hx hy ((r42TranslatedProfile (profile d) _).height_nonpos _),
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩


/-- The literal projected rim lies in the widened plateau of the marked cap. -/
def r42MarkedRim : Set Phase :=
  (fun p : Phase ↦ rellichHorizontalPoint (r42MarkedShift+p)) ⁻¹' r42ProjectedRim

theorem measurableSet_r42MarkedRim : MeasurableSet r42MarkedRim :=
  measurableSet_r42ProjectedRim.preimage
    (rellichHorizontalPoint.continuous.comp (continuous_const.add continuous_id)).measurable

theorem r42MarkedRim_subset_traceWindow {T : Phase → ℝ} (d : PeriodicGraphData T) :
    r42MarkedRim ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi := by
  intro p hp
  let x := rellichHorizontalPoint (r42MarkedShift+p)
  have h₀ : x 0 = p.1-3/10 := by
    change (-3/10:ℝ)+p.1 = _
    ring
  have h₁ : x 1 = p.2-3/10 := by
    change (-3/10:ℝ)+p.2 = _
    ring
  have hx : x ∈ r42ProjectedSupport := hp.1
  have hc : (Certificate.c : ℝ) ≤ 51/200 := by
    norm_num [Certificate.c, Certificate.a, Certificate.w]
  refine r42RimCap_includes_plateau d ?_ ?_
  · rw [← h₀]
    exact (abs_le.mpr hx.1).trans hc
  · rw [← h₁]
    exact (abs_le.mpr hx.2).trans hc

theorem volume_r42MarkedRim :
    volume r42MarkedRim = volume r42ProjectedRim := by
  have h := measurePreserving_rellichHorizontalPoint.comp (measurePreserving_r42_phaseShift r42MarkedShift)
  exact h.measure_preimage measurableSet_r42ProjectedRim.nullMeasurableSet

end

end ABG4.Periodic
