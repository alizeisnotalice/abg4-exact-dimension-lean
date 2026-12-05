module

public import ABG4.WeightedPeriodicAverage
public import ABG4.PeriodicFlux
public import ABG4.PeriodicPropagation
public import ABG4.RellichR42ModelGradient

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Function Harmonic InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Interval Real

noncomputable section

def r42ScaledHorizontalPhase (p : Phase) : Phase :=
  (p.1/epsilon, -(p.1/epsilon)/2 + Real.sqrt 3*(p.2/epsilon)/2)

def r42PeriodX : ℝ := 4*π*epsilon
def r42PeriodY : ℝ := 4*π*epsilon/Real.sqrt 3

theorem r42PeriodX_pos : 0 < r42PeriodX := by
  unfold r42PeriodX
  exact mul_pos (by positivity) epsilon_pos
theorem r42PeriodY_pos : 0 < r42PeriodY :=
  div_pos r42PeriodX_pos (by positivity)

theorem r42_scaledHorizontalPhase_continuous : Continuous r42ScaledHorizontalPhase := by
  unfold r42ScaledHorizontalPhase
  fun_prop

private theorem r42_phase_periodX {f : Phase → ℝ}
    (h : ∀ p : Phase, ∀ i j : ℤ,
      f (p.1+(i:ℝ)*(2*π),p.2+(j:ℝ)*(2*π)) = f p) (y : ℝ) :
    Periodic (fun x ↦ f (r42ScaledHorizontalPhase (x,y))) r42PeriodX := by
  intro x
  have hx : r42ScaledHorizontalPhase (x+r42PeriodX,y) =
      ((r42ScaledHorizontalPhase (x,y)).1+(2:ℤ)*(2*π),
        (r42ScaledHorizontalPhase (x,y)).2+(-1:ℤ)*(2*π)) := by
    unfold r42ScaledHorizontalPhase r42PeriodX
    ext <;> push_cast <;> field_simp [epsilon_pos.ne'] <;> ring
  change f (r42ScaledHorizontalPhase (x+r42PeriodX,y)) = _
  rw [hx]
  exact h _ 2 (-1)

private theorem r42_phase_periodY {f : Phase → ℝ}
    (h : ∀ p : Phase, ∀ i j : ℤ,
      f (p.1+(i:ℝ)*(2*π),p.2+(j:ℝ)*(2*π)) = f p) (x : ℝ) :
    Periodic (fun y ↦ f (r42ScaledHorizontalPhase (x,y))) r42PeriodY := by
  intro y
  have hy : r42ScaledHorizontalPhase (x,y+r42PeriodY) =
      ((r42ScaledHorizontalPhase (x,y)).1+(0:ℤ)*(2*π),
        (r42ScaledHorizontalPhase (x,y)).2+(1:ℤ)*(2*π)) := by
    have h₃ : (√(3:ℝ)) ≠ 0 := (by positivity : 0 < √(3:ℝ)).ne'
    unfold r42ScaledHorizontalPhase r42PeriodY
    ext <;> push_cast <;> field_simp [epsilon_pos.ne', h₃] <;> ring
  change f (r42ScaledHorizontalPhase (x,y+r42PeriodY)) = _
  rw [hy]
  exact h _ 0 1

/-- The exact rectangular mean in the physical grid agrees with the
reciprocal-phase mean. There are two phase periods in its horizontal axis. -/
theorem r42_rectanglePeriodicMean_eq_phaseAverage {f : Phase → ℝ} (hf : Continuous f)
    (h : ∀ p : Phase, ∀ i j : ℤ,
      f (p.1+(i:ℝ)*(2*π),p.2+(j:ℝ)*(2*π)) = f p) :
    rectanglePeriodicMean (f ∘ r42ScaledHorizontalPhase) r42PeriodX r42PeriodY =
      phaseAverage f := by
  let hX := r42PeriodX
  let hY := r42PeriodY
  let j := fun x : ℝ ↦ ∫ y in (0:ℝ)..(2*π), f (x,y)
  let g := fun x y : ℝ ↦ f (r42ScaledHorizontalPhase (x,y))
  let c : ℝ := Real.sqrt 3/(2*epsilon)
  have hc : 0 < c := div_pos (by positivity) (mul_pos (by norm_num) epsilon_pos)
  have hper_x (y : ℝ) : Periodic (fun x ↦ f (x,y)) (2*π) := fun x ↦ by
    simpa using h (x,y) 1 0
  have hper_y (x : ℝ) : Periodic (fun y ↦ f (x,y)) (2*π) := fun y ↦ by
    simpa using h (x,y) 0 1
  have hI0 : IntegrableOn g.uncurry (uIoc 0 hX ×ˢ uIoc 0 hY) :=
    ((hf.comp r42_scaledHorizontalPhase_continuous).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hI1 : IntegrableOn (fun p : Phase ↦ f p) (uIoc 0 (2*π) ×ˢ uIoc 0 (2*π)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hMul : c * hY = 2*π := by
    have h₃ : (√(3:ℝ)) ≠ 0 := (by positivity : 0 < √(3:ℝ)).ne'
    dsimp [c,hY,r42PeriodY]
    field_simp [epsilon_pos.ne',h₃]
    ring
  have hInner (x : ℝ) : (∫ y in (0:ℝ)..hY, g x y) = c⁻¹*j (x/epsilon) := by
    let b := -(x/epsilon)/2
    have he (y : ℝ) : g x y = f (x/epsilon,c*y+b) := by
      dsimp [g,r42ScaledHorizontalPhase,c,b]
      congr 1
      ext <;> ring
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_add (fun y ↦ f (x/epsilon,y)) hc.ne',
      mul_zero,zero_add,hMul,add_comm (2*π), (hper_y _).intervalIntegral_add_eq b 0, zero_add]
    rfl
  have hjc : Continuous j :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x y ↦ f (x,y))
      hf 0 (2*π)
  have hjp : Periodic j (2*π) := fun x ↦ by simp only [j,hper_x _ x]
  have hTwo := hjp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0
    (fun a b ↦ hjc.intervalIntegrable a b)
  have hTwo' : (∫ x in (0:ℝ)..(4*π), j x) = 2*(∫ x in (0:ℝ)..(2*π), j x) := by
    norm_num [zsmul_eq_mul] at hTwo
    simpa only [show (2:ℝ)*(2*π) = 4*π by ring] using hTwo
  change ((∫ y in (0:ℝ)..hY, (∫ x in (0:ℝ)..hX, g x y)/hX)/hY) = _
  simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_intervalIntegral_swap (F := g) hI0]
  simp_rw [hInner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div j epsilon_pos.ne']
  simp only [zero_div,smul_eq_mul]
  rw [show hX/epsilon = 4*π by unfold hX r42PeriodX; field_simp [epsilon_pos.ne'], hTwo']
  unfold phaseAverage
  rw [← intervalIntegral_intervalIntegral_swap (F := fun x y ↦ f (x,y)) hI1]
  change hY⁻¹*(hX⁻¹*(c⁻¹*(epsilon*(2*∫ x in (0:ℝ)..(2*π), j x)))) =
    (∫ x in (0:ℝ)..(2*π), j x)/(2*π)^2
  have hX' : hX ≠ 0 := r42PeriodX_pos.ne'
  have hY' : hY ≠ 0 := r42PeriodY_pos.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hPref : hY*hX*c = epsilon*2*(2*π)^2 := by
    calc
      _ = hX*(c*hY) := by ring
      _ = _ := by rw [hMul, show hX = 4*π*epsilon from rfl]; ring
  calc
    _ = (epsilon*2*(∫ x in (0:ℝ)..(2*π), j x))/(hY*hX*c) := by
      field_simp [hX',hY',hc.ne']
    _ = _ := by rw [hPref]; field_simp [epsilon_pos.ne',hπ]

/-- Projected mass per unit area of the exact periodic graph. -/
def r42PhaseMass (T : Phase → ℝ) (p : Phase) : ℝ :=
  Q p (T p)/vertical p (T p)

theorem r42_phaseMass_continuous {T : Phase → ℝ} (hT : Continuous T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) :
    Continuous (r42PhaseMass T) := by
  have h : Continuous (fun p ↦ (p,T p)) := continuous_id.prodMk hT
  have hu : Continuous (fun p ↦ phaseU p (T p)) :=
    (partial_smooth (((1,0),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hv : Continuous (fun p ↦ phaseV p (T p)) :=
    (partial_smooth (((0,1),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hz : Continuous (fun p ↦ vertical p (T p)) :=
    (partial_smooth (((0,0),1) : Phase × ℝ) (n := 1)).continuous.comp h
  have hq : Continuous (fun p ↦ Q p (T p)) := by unfold Q; fun_prop
  exact hq.div hz fun p ↦ ((by norm_num : (0:ℝ) < 1/8).trans_le (hV p)).ne'

theorem r42_phaseEntropyDensity_continuous {T : Phase → ℝ} (hT : Continuous T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) :
    Continuous (phaseEntropyDensity T) := by
  have h : Continuous (fun p ↦ (p,T p)) := continuous_id.prodMk hT
  have hu : Continuous (fun p ↦ phaseU p (T p)) :=
    (partial_smooth (((1,0),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hv : Continuous (fun p ↦ phaseV p (T p)) :=
    (partial_smooth (((0,1),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hz : Continuous (fun p ↦ vertical p (T p)) :=
    (partial_smooth (((0,0),1) : Phase × ℝ) (n := 1)).continuous.comp h
  have hq : Continuous (fun p ↦ Q p (T p)) := by unfold Q; fun_prop
  exact (r42_phaseMass_continuous hT hV).mul ((Real.continuous_sqrt.comp hq).log
    (fun p ↦ (Real.sqrt_pos.2 (Q_pos ((by norm_num : (0:ℝ) < 1/8).trans_le (hV p)))).ne'))

private theorem r42_phaseDensities_periodic {T : Phase → ℝ}
    (hTper : PeriodicPropagation.PhasePeriodic T) (p : Phase) (i j : ℤ) :
    r42PhaseMass T (PeriodicPropagation.translate p i j) = r42PhaseMass T p ∧
      phaseEntropyDensity T (PeriodicPropagation.translate p i j) = phaseEntropyDensity T p := by
  have hp := hTper p i j
  simp only [r42PhaseMass, phaseEntropyDensity, Q, phaseU, phaseV, vertical, hp,
    PeriodicPropagation.directional_translate, and_self]

theorem r42_periodic_densities_exact_means {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : ContDiff ℝ 1 T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) :
    rectanglePeriodicMean (r42PhaseMass T ∘ r42ScaledHorizontalPhase) r42PeriodX r42PeriodY = 1 ∧
      rectanglePeriodicMean (phaseEntropyDensity T ∘ r42ScaledHorizontalPhase) r42PeriodX r42PeriodY =
        periodMean T := by
  have hP (p : Phase) : 0 < vertical p (T p) := (by norm_num : (0:ℝ) < 1/8).trans_le (hV p)
  have hMass := phaseAverage_Q_div_vertical hT d.root hP hTper
  have hEnt := (periodMean_eq_physicalSignedEntropy hT d.root hP hTper).trans
    (physicalSignedEntropy_eq_phaseAverage hT d.root hP)
  rw [r42_rectanglePeriodicMean_eq_phaseAverage (r42_phaseMass_continuous hT.continuous hV)
    (fun p i j ↦ (r42_phaseDensities_periodic hTper p i j).1),
    r42_rectanglePeriodicMean_eq_phaseAverage (r42_phaseEntropyDensity_continuous hT.continuous hV)
    (fun p i j ↦ (r42_phaseDensities_periodic hTper p i j).2)]
  exact ⟨hMass,hEnt.symm⟩

theorem r42_log_abs_le {a : ℝ} (hlo : (1/16:ℝ) ≤ a) (hhi : a ≤ 128) :
    |Real.log a| ≤ 7 := by
  have ha : 0 < a := (by norm_num : (0:ℝ) < 1/16).trans_le hlo
  have h₀ := Real.log_le_log (by norm_num : (0:ℝ) < 1/16) hlo
  have h₁ := Real.log_le_log ha hhi
  rw [show (1/16:ℝ) = ((2:ℝ)^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at h₀
  rw [show (128:ℝ) = (2:ℝ)^7 by norm_num, Real.log_pow] at h₁
  have ht : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  norm_num at h₀ h₁
  exact abs_le.mpr ⟨by linarith [h₀,ht],by linarith [h₁,ht]⟩

theorem r42_periodic_flux_bounds {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) (p : Phase) :
    Real.sqrt (Q p (T p)) ∈ Icc (1/8:ℝ) 10 ∧
      |r42PhaseMass T p| ≤ (2:ℝ)^13 ∧ |phaseEntropyDensity T p| ≤ (2:ℝ)^13 := by
  let y := PeriodicPropagation.point p (T p)
  have hy : 0 ≤ y 2 := (d.height p).1
  have hp : phase y = p := PeriodicPropagation.phase_point _ _
  have hQ : Q p (T p) = ‖gradient physicalG y‖^2 := by
    simpa only [hp,PeriodicPropagation.point_height,y] using Q_eq_physical_gradient y
  have hN : ‖gradient physicalG y‖ ≤ 10 := by
    calc
      _ = ‖fderiv ℝ physicalG y‖ := by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      _ ≤ _ := physicalG_fderiv_norm_le_ten y hy
  have hLow : (1/8:ℝ) ≤ Real.sqrt (Q p (T p)) := by
    have h := hV p
    have hQsmall : (1/8:ℝ)^2 ≤ Q p (T p) := by
      unfold Q
      nlinarith only [h,sq_nonneg (phaseU p (T p)-phaseV p (T p)/2),sq_nonneg (phaseV p (T p))]
    exact (Real.le_sqrt (by norm_num) (le_trans (sq_nonneg _) hQsmall)).2 hQsmall
  have hHigh : Real.sqrt (Q p (T p)) ≤ 10 := by
    rw [hQ, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hN
  have hB : |r42PhaseMass T p| ≤ 800 := by
    have hVp : 0 < vertical p (T p) := (by norm_num : (0:ℝ) < 1/8).trans_le (hV p)
    have hQ' : 0 ≤ Q p (T p) := hQ ▸ sq_nonneg _
    rw [r42PhaseMass, abs_of_nonneg (div_nonneg hQ' hVp.le), div_le_iff₀ hVp]
    have hN' : ‖gradient physicalG y‖^2 ≤ 10^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hN
    rw [hQ]
    linarith only [hN',hV p]
  have hLog := r42_log_abs_le (show (1/16:ℝ) ≤ √(Q p (T p)) from
    (by norm_num : (1/16:ℝ) ≤ 1/8).trans hLow)
    (show √(Q p (T p)) ≤ 128 from hHigh.trans (by norm_num))
  refine ⟨⟨hLow,hHigh⟩, hB.trans (by norm_num), ?_⟩
  change |r42PhaseMass T p*Real.log (√(Q p (T p)))| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hB hLog (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem r42_period_add_le : r42PeriodX+r42PeriodY ≤ (2:ℝ)^5*epsilon := by
  have hπ : π ≤ 4 := Real.pi_lt_four.le
  have hx : r42PeriodX ≤ 16*epsilon := by
    unfold r42PeriodX
    exact mul_le_mul_of_nonneg_right (by linarith only [hπ]) epsilon_pos.le
  have hs : (1:ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hy : r42PeriodY ≤ r42PeriodX := by
    change r42PeriodX/√3 ≤ r42PeriodX
    exact div_le_self r42PeriodX_pos.le hs
  norm_num
  linarith only [hx,hy]

private theorem r42_weighted_wave_error {w f : Phase → ℝ} (hw : ContDiff ℝ 1 w)
    (hf : Continuous f)
    (hPer : ∀ p : Phase, ∀ i j : ℤ,
      f (p.1+(i:ℝ)*(2*π),p.2+(j:ℝ)*(2*π)) = f p)
    (hB : ∀ p, |f p| ≤ (2:ℝ)^13)
    (hM : ∀ p ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ), |w p| ≤ (2:ℝ)^12)
    (hL : ∀ p ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ), ‖fderiv ℝ w p‖ ≤ (2:ℝ)^30) :
    |∫ p in Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ),
      w p*(f (r42ScaledHorizontalPhase p)-phaseAverage f)| ≤ (Certificate.P:ℝ)/2 := by
  let r := (Certificate.d:ℝ)
  have hNon : -r ≤ r := by norm_num [r,Certificate.d,Certificate.a,Certificate.w]
  have hLen : r-(-r) ≤ (1/2:ℝ) := by norm_num [r,Certificate.d,Certificate.a,Certificate.w]
  have hErr := weighted_periodic_square_error_of_contDiff r42PeriodX_pos r42PeriodY_pos hNon
    (hf.comp r42_scaledHorizontalPhase_continuous) hw (r42_phase_periodX hPer) (r42_phase_periodY hPer)
    (fun p ↦ hB (r42ScaledHorizontalPhase p)) hM hL
  rw [r42_rectanglePeriodicMean_eq_phaseAverage hf hPer] at hErr
  refine hErr.trans ?_
  calc
    _ ≤ 2*(2:ℝ)^13*((2:ℝ)^5*epsilon)*((2:ℝ)^12+(2:ℝ)^30*(1/2))*(1/2) := by
      have hl := sub_nonneg.mpr hNon
      have he := epsilon_pos
      gcongr
      exact r42_period_add_le
    _ ≤ _ := by norm_num [epsilon,Certificate.P,Certificate.eps]

/-- Both actual periodic waves satisfy half the published scalar budget on
the exact centered core square, for the smooth weights used by the old
normalized potential. -/
theorem r42_weighted_actual_wave_errors
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    {w : Phase → ℝ} (hw : ContDiff ℝ 1 w)
    (hM : ∀ p ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ), |w p| ≤ (2:ℝ)^12)
    (hL : ∀ p ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ), ‖fderiv ℝ w p‖ ≤ (2:ℝ)^30) :
    let S := Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ) ×ˢ
        Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ)
    |∫ p in S, w p*(r42PhaseMass T (r42ScaledHorizontalPhase p)-1)| ≤ (Certificate.P:ℝ)/2 ∧
      |∫ p in S, w p*(phaseEntropyDensity T (r42ScaledHorizontalPhase p)-periodMean T)| ≤
        (Certificate.P:ℝ)/2 := by
  have hPos (p : Phase) : 0 < vertical p (T p) :=
    (by norm_num : (0:ℝ) < 1/8).trans_le (hV p)
  have hMass : phaseAverage (r42PhaseMass T) = 1 :=
    phaseAverage_Q_div_vertical hT d.root hPos hTper
  have hEnt : phaseAverage (phaseEntropyDensity T) = periodMean T :=
    ((periodMean_eq_physicalSignedEntropy hT d.root hPos hTper).trans
      (physicalSignedEntropy_eq_phaseAverage hT d.root hPos)).symm
  let mF := r42_weighted_wave_error hw (r42_phaseMass_continuous hT.continuous hV)
    (fun p i j ↦ (r42_phaseDensities_periodic hTper p i j).1)
    (fun p ↦ (r42_periodic_flux_bounds d hV p).2.1) hM hL
  let eF := r42_weighted_wave_error hw (r42_phaseEntropyDensity_continuous hT.continuous hV)
    (fun p i j ↦ (r42_phaseDensities_periodic hTper p i j).2)
    (fun p ↦ (r42_periodic_flux_bounds d hV p).2.2) hM hL
  exact ⟨hMass ▸ mF,hEnt ▸ eF⟩

#print axioms r42_weighted_actual_wave_errors

#print axioms r42_periodic_densities_exact_means
#print axioms r42_periodic_flux_bounds

#print axioms r42_rectanglePeriodicMean_eq_phaseAverage

end
end ABG4.Periodic
