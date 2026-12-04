module

public import ABG4.PeriodicInterval

@[expose] public section

namespace ABG4.Periodic
open Filter Finset MeasureTheory Real Set
open scoped Topology

/-- The normalized Lebesgue average over one phase square. -/
noncomputable def phaseAverage (f : Phase → ℝ) : ℝ :=
  (∫ y in 0..(2*π), ∫ x in 0..(2*π), f (x,y))/(2*π)^2

private theorem two_pi_pos : 0 < 2*π := by positivity

private theorem continuous_period_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x in 0..(2*π), f y x) := by
  simpa only [intervalIntegral.integral_of_le two_pi_pos.le, integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hf
      (isCompact_Icc (a := 0) (b := 2*π)))

theorem continuous_phaseAverage {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {f : X → Phase → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => phaseAverage (f t)) := by
  unfold phaseAverage
  apply Continuous.div_const
  apply continuous_period_integral
  apply continuous_period_integral (X := X × ℝ)
  exact hf.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))

private theorem continuous_phase_integral {f : Phase → ℝ} (hf : Continuous f) :
    Continuous (fun y => ∫ x in 0..(2*π), f (x,y)) :=
  continuous_period_integral (hf.comp (continuous_snd.prodMk continuous_fst))

theorem phaseAverage_const (c : ℝ) : phaseAverage (fun _ => c) = c := by
  unfold phaseAverage
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 two_pi_pos.ne')]

theorem phaseAverage_add {f g : Phase → ℝ} (hf : Continuous f) (hg : Continuous g) :
    phaseAverage (fun p => f p + g p) = phaseAverage f + phaseAverage g := by
  unfold phaseAverage
  have h (y : ℝ) : (∫ x in 0..(2*π), f (x,y) + g (x,y)) =
      (∫ x in 0..(2*π), f (x,y)) + (∫ x in 0..(2*π), g (x,y)) :=
    intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 (2*π))
      ((hg.comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 (2*π))
  simp_rw [h]
  rw [intervalIntegral.integral_add ((continuous_phase_integral hf).intervalIntegrable _ _)
    ((continuous_phase_integral hg).intervalIntegrable _ _), add_div]

theorem phaseAverage_const_mul (c : ℝ) (f : Phase → ℝ) :
    phaseAverage (fun p => c * f p) = c * phaseAverage f := by
  simp only [phaseAverage, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem phaseAverage_sub {f g : Phase → ℝ} (hf : Continuous f) (hg : Continuous g) :
    phaseAverage (fun p => f p - g p) = phaseAverage f - phaseAverage g := by
  simp only [sub_eq_add_neg]
  have hneg : Continuous (fun p => -g p) := hg.neg
  rw [phaseAverage_add hf hneg, show (fun p => -g p) = (fun p => (-1:ℝ) * g p) by simp,
    phaseAverage_const_mul, neg_one_mul]

theorem phaseAverage_sum {ι : Type*} (s : Finset ι) (f : ι → Phase → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    phaseAverage (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, phaseAverage (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseAverage_const]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [phaseAverage_add (hf i (mem_insert_self i s)) (continuous_finsetSum s hs), ih hs]

private theorem integral_cos_int_add (n : ℤ) (hn : n ≠ 0) (c : ℝ) :
    (∫ x in 0..(2*π), cos ((n:ℝ)*x+c)) = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => sin ((n:ℝ)*y+c)/(n:ℝ))
      (cos ((n:ℝ)*x+c)) x := by
    convert (((hasDerivAt_id x).const_mul (n:ℝ)).add_const c).sin.div_const (n:ℝ) using 1 <;>
      simp [hn']
  have hc : Continuous (fun x : ℝ => cos ((n:ℝ)*x+c)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  rw [add_comm ((n:ℝ)*(2*π)) c, Real.sin_add_int_mul_two_pi]
  simp

private theorem phaseAverage_cos (k : ℤ × ℤ) (hk : k.1 ≠ 0 ∨ k.2 ≠ 0) :
    phaseAverage (fun p => cos ((k.1:ℝ)*p.1+(k.2:ℝ)*p.2)) = 0 := by
  by_cases h : k.1 = 0
  · have h₂ := hk.resolve_left (fun hn => hn h)
    simp only [phaseAverage, h, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => cos ((k.2:ℝ)*y)) = (fun y => cos ((k.2:ℝ)*y+0)) by simp,
      integral_cos_int_add k.2 h₂ 0, mul_zero, zero_div]
  · simp only [phaseAverage, integral_cos_int_add k.1 h, intervalIntegral.integral_zero, zero_div]

/-- The finite oscillatory sum in the parameter `t = exp (-M)`. -/
private noncomputable def modalSum (a : ℕ → (ℤ × ℤ) → Phase → ℝ)
    (t : ℝ) (p : Phase) : ℝ :=
  ∑ m ∈ shells, ∑ k ∈ modes m, t ^ √(m:ℝ) * a m k p

private theorem modalSum_continuous {a : ℕ → (ℤ × ℤ) → Phase → ℝ}
    (ha : ∀ m k, Continuous (a m k)) :
    Continuous (Function.uncurry (modalSum a)) := by
  unfold Function.uncurry modalSum
  apply continuous_finsetSum
  intro m _
  apply continuous_finsetSum
  intro k _
  exact ((Real.continuous_rpow_const (Real.sqrt_nonneg (m:ℝ))).comp continuous_fst).mul
    ((ha m k).comp continuous_snd)

private theorem modalSum_zero (a : ℕ → (ℤ × ℤ) → Phase → ℝ) (p : Phase) :
    modalSum a 0 p = 0 := by
  unfold modalSum
  apply Finset.sum_eq_zero
  intro m hm
  have hm' : 0 < m := by
    have h0 : 0 ∉ shells := by decide
    exact Nat.pos_of_ne_zero (fun h => h0 (h ▸ hm))
  have hmR : (0:ℝ) < m := by exact_mod_cast hm'
  simp only [Real.zero_rpow (Real.sqrt_pos.2 hmR).ne', zero_mul, Finset.sum_const_zero]

private theorem modalSum_exp (a : ℕ → (ℤ × ℤ) → Phase → ℝ) (M : ℝ) (p : Phase) :
    modalSum a (exp (-M)) p = ∑ m ∈ shells, ∑ k ∈ modes m, exp (-√(m:ℝ)*M) * a m k p := by
  unfold modalSum
  simp_rw [← Real.exp_mul, neg_mul, mul_comm M]

private noncomputable def verticalCoeff (m : ℕ) (k : ℤ × ℤ) (p : Phase) : ℝ :=
  weight m * (-√(m:ℝ)) * cos ((k.1:ℝ)*p.1+(k.2:ℝ)*p.2)

private noncomputable def horizontalCoeff (v : Phase) (m : ℕ) (k : ℤ × ℤ) (p : Phase) : ℝ :=
  weight m * (-((k.1:ℝ)*v.1+(k.2:ℝ)*v.2) * sin ((k.1:ℝ)*p.1+(k.2:ℝ)*p.2))

private theorem vertical_eq_modalSum (p : Phase) (M : ℝ) :
    vertical p M = 1 + modalSum verticalCoeff (exp (-M)) p := by
  rw [vertical_eq_sum, modalSum_exp]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  unfold verticalCoeff phaseMode
  ring

/-- Every nonconstant Fourier mode contributes zero to the average vertical derivative. -/
theorem phaseAverage_vertical (M : ℝ) : phaseAverage (fun p => vertical p M) = 1 := by
  let F (m : ℕ) (k : ℤ × ℤ) (p : Phase) := exp (-√(m:ℝ)*M) * verticalCoeff m k p
  have hF (m : ℕ) (k : ℤ × ℤ) : Continuous (F m k) := by unfold F verticalCoeff; fun_prop
  have hsum (m : ℕ) : Continuous (fun p => ∑ k ∈ modes m, F m k p) :=
    continuous_finsetSum _ (fun k _ => hF m k)
  simp_rw [vertical_eq_modalSum, modalSum_exp]
  rw [phaseAverage_add continuous_const (continuous_finsetSum _ (fun m _ => hsum m)),
    phaseAverage_const, phaseAverage_sum shells _ (fun m _ => hsum m)]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro m _
  rw [phaseAverage_sum (modes m) _ (fun k _ => hF m k)]
  apply Finset.sum_eq_zero
  intro k hk
  have h : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    rcases (Finset.mem_filter.mp hk).2.1 with h | h
    · exact Or.inl h.ne'
    · exact Or.inr h.2.ne'
  simp only [F, verticalCoeff, phaseAverage_const_mul, phaseAverage_cos k h, mul_zero]

private theorem horizontal_eq_modalSum (v p : Phase) (M : ℝ) :
    directional (v,0) p M = modalSum (horizontalCoeff v) (exp (-M)) p := by
  rw [ABG4.PeriodicInterval.horizontal_eq_sum, modalSum_exp]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  unfold horizontalCoeff
  ring

private noncomputable def topFluxParameter (t : ℝ) (p : Phase) : ℝ :=
  let D := 1 + modalSum verticalCoeff t p
  let U := modalSum (horizontalCoeff (1,0)) t p
  let V := modalSum (horizontalCoeff (0,1)) t p
  (U - V/2)^2 + (3/4)*V^2 - D^2

private theorem topFluxParameter_continuous : Continuous (Function.uncurry topFluxParameter) := by
  have hD := modalSum_continuous (a := verticalCoeff) (fun m k => by unfold verticalCoeff; fun_prop)
  have hH (v : Phase) := modalSum_continuous (a := horizontalCoeff v)
    (fun m k => by unfold horizontalCoeff; fun_prop)
  unfold Function.uncurry at hD hH
  unfold Function.uncurry topFluxParameter
  dsimp only
  fun_prop

private theorem topFlux_eq_parameter (M : ℝ) (p : Phase) :
    Q p M - 2 * (vertical p M)^2 = topFluxParameter (exp (-M)) p := by
  unfold Q topFluxParameter phaseU phaseV
  rw [vertical_eq_modalSum, horizontal_eq_modalSum, horizontal_eq_modalSum]
  ring

private theorem topFluxParameter_zero : topFluxParameter 0 = (fun _ => (-1:ℝ)) := by
  funext p
  norm_num [topFluxParameter, modalSum_zero]

private theorem tendsto_exp_neg_atTop : Tendsto (fun M : ℝ => exp (-M)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- The upper flux converges uniformly to its affine value on the closed phase square. -/
theorem tendstoUniformlyOn_topFlux :
    TendstoUniformlyOn (fun M : ℝ => fun p : Phase => Q p M - 2 * (vertical p M)^2)
      (fun _ => -1) atTop (Icc ((0,0) : Phase) (2*π,2*π)) := by
  let F := (⟨Function.uncurry topFluxParameter, topFluxParameter_continuous⟩ :
    ContinuousMap (ℝ × Phase) ℝ).curry
  have h := (F.continuous.tendsto 0).comp tendsto_exp_neg_atTop
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h
    (Icc ((0,0) : Phase) (2*π,2*π)) isCompact_Icc
  change TendstoUniformlyOn (fun M => topFluxParameter (exp (-M))) (topFluxParameter 0)
    atTop _ at hu
  simpa only [topFlux_eq_parameter, topFluxParameter_zero] using hu

/-- The normalized upper flux for the Rellich identity tends to its affine value. -/
theorem tendsto_phaseAverage_topFlux :
    Tendsto (fun M : ℝ => phaseAverage (fun p => Q p M - 2 * (vertical p M)^2))
      atTop (𝓝 (-1)) := by
  have h := ((continuous_phaseAverage topFluxParameter_continuous).tendsto 0).comp
    tendsto_exp_neg_atTop
  change Tendsto (fun M => phaseAverage (topFluxParameter (exp (-M)))) atTop
    (𝓝 (phaseAverage (topFluxParameter 0))) at h
  simpa only [topFlux_eq_parameter, topFluxParameter_zero, phaseAverage_const] using h

end ABG4.Periodic
