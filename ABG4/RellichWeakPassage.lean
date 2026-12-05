module

public import ABG4.RellichWeakCompactness
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Lower semicontinuity of the weighted graph trace energy

The graph Jacobian can vary with the smooth approximations. Bounded Jacobians
converging almost everywhere give the limiting surface-area estimate once the
weak gradient trace has been identified on the common projected coordinates.
-/

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_of_bounded_mul_energy {q J : X → ℝ} (hq : Integrable q μ)
    (hJm : AEStronglyMeasurable J μ) {C : ℝ} (hJ : ∀ᵐ x ∂μ, 0 ≤ J x ∧ J x ≤ C) :
    Integrable (fun x ↦ J x*q x) μ :=
  hq.bdd_mul hJm (hJ.mono fun x hx ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)

private theorem sqrt_mul_sqrt_compare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ Real.sqrt a * Real.sqrt b) : b ≤ a := by
  by_contra! hba
  have hs := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt ha hba)
    (Real.sqrt_pos.2 (ha.trans_lt hba))
  rw [← sq, Real.sq_sqrt hb] at hs
  exact (not_lt_of_ge h) hs

set_option maxHeartbeats 800000 in
/-- Weighted Hilbert trace energy is lower semicontinuous under almost-everywhere
convergence of bounded, positive weights and weak convergence of the traces.
It suffices to test the latter against the limiting trace times the limiting
weight. The right-hand energy bounds may themselves converge. -/
theorem weightedTraceEnergy_le_of_pairing_tendsto
    (u : ℕ → X → E) (v : X → E) (J : ℕ → X → ℝ) (J₀ : X → ℝ)
    (R : ℕ → ℝ) (r C : ℝ)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hum : ∀ n, AEStronglyMeasurable (u n) μ) (hvm : AEStronglyMeasurable v μ)
    (hu : ∀ n, Integrable (fun x ↦ ‖u n x‖^2) μ)
    (hv : Integrable (fun x ↦ ‖v x‖^2) μ)
    (hJm : ∀ n, AEStronglyMeasurable (J n) μ) (hJ₀m : AEStronglyMeasurable J₀ μ)
    (hJ : ∀ n, ∀ᵐ x ∂μ, 1 ≤ J n x ∧ J n x ≤ C)
    (hJ₀ : ∀ᵐ x ∂μ, 1 ≤ J₀ x ∧ J₀ x ≤ C)
    (hWeight : ∀ᵐ x ∂μ, Tendsto (fun n ↦ J n x) atTop (𝓝 (J₀ x)))
    (hR : ∀ n, (∫ x, J n x * ‖u n x‖^2 ∂μ) ≤ R n)
    (hr : Tendsto R atTop (𝓝 r))
    (hPair : Tendsto (fun n ↦ ∫ x, J₀ x * ⟪u n x,v x⟫_ℝ ∂μ) l
      (𝓝 (∫ x, J₀ x * ‖v x‖^2 ∂μ))) :
    (∫ x, J₀ x * ‖v x‖^2 ∂μ) ≤ r := by
  let q : X → ℝ := fun x ↦ ‖v x‖^2
  let T : ℕ → X → ℝ := fun n x ↦ (J₀ x)^2 / J n x * q x
  let E₀ := ∫ x, J₀ x * q x ∂μ
  have hTm (n : ℕ) : AEStronglyMeasurable (T n) μ := by
    have h : AEMeasurable (fun x ↦ (J₀ x * J₀ x / J n x) * q x) μ :=
      (((hJ₀m.aemeasurable.mul hJ₀m.aemeasurable).div (hJm n).aemeasurable).mul
        hv.aestronglyMeasurable.aemeasurable)
    simpa only [T, pow_two] using h.aestronglyMeasurable
  have hT0 (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ T n x := by
    filter_upwards [hJ n] with x hx
    exact mul_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans hx.1)) (sq_nonneg _)
  have hTBound (n : ℕ) : ∀ᵐ x ∂μ, T n x ≤ C^2 * q x := by
    filter_upwards [hJ₀, hJ n] with x hx₀ hx
    have hd := div_le_self (sq_nonneg (J₀ x)) hx.1
    have hsq : (J₀ x)^2 ≤ C^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx₀.2) (show 0 ≤ C + J₀ x by linarith [hx₀.1])]
    exact mul_le_mul_of_nonneg_right (hd.trans hsq) (sq_nonneg _)
  have hTi (n : ℕ) : Integrable (T n) μ :=
    (hv.const_mul (C^2)).mono_nonneg (hTm n) (hT0 n) (hTBound n)
  have hTlim : Tendsto (fun n ↦ ∫ x, T n x ∂μ) atTop (𝓝 E₀) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ C^2*q x) hTm (hv.const_mul _)
    · intro n
      filter_upwards [hT0 n, hTBound n] with x hx hxb
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hxb
    · filter_upwards [hWeight,hJ₀] with x hx hx₀
      have hne : J₀ x ≠ 0 := (zero_lt_one.trans_le hx₀.1).ne'
      have hDiv : (J₀ x)^2 / J₀ x = J₀ x := by field_simp
      have h := ((tendsto_const_nhds (x := (J₀ x)^2)).div hx hne).mul_const (q x)
      change Tendsto (T · x) atTop (𝓝 (((J₀ x)^2 / J₀ x) * q x)) at h
      rw [hDiv] at h
      exact h
  have hR0 (n : ℕ) : 0 ≤ R n := by
    refine (integral_nonneg_of_ae ?_).trans (hR n)
    exact (hJ n).mono fun x hx ↦ mul_nonneg (zero_le_one.trans hx.1) (sq_nonneg _)
  have hr0 : 0 ≤ r := le_of_tendsto_of_tendsto' tendsto_const_nhds hr hR0
  have hE₀ : 0 ≤ E₀ := by
    exact integral_nonneg_of_ae (hJ₀.mono fun x hx ↦
      mul_nonneg (zero_le_one.trans hx.1) (sq_nonneg _))
  have hCS (n : ℕ) : (∫ x, J₀ x * ⟪u n x, v x⟫_ℝ ∂μ) ≤
      Real.sqrt (R n) * Real.sqrt (∫ x, T n x ∂μ) := by
    let a := fun x ↦ Real.sqrt (J n x) * ‖u n x‖
    let b := fun x ↦ (J₀ x / Real.sqrt (J n x)) * ‖v x‖
    have haMeas : AEStronglyMeasurable a μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hJm n)).mul (hum n).norm
    have hbMeas : AEStronglyMeasurable b μ := by
      have h : AEMeasurable b μ :=
        (hJ₀m.aemeasurable.div
          (Real.continuous_sqrt.comp_aestronglyMeasurable (hJm n)).aemeasurable).mul
          hvm.norm.aemeasurable
      exact h.aestronglyMeasurable
    have ha0 : ∀ᵐ x ∂μ, 0 ≤ a x := Eventually.of_forall fun x ↦
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hb0 : ∀ᵐ x ∂μ, 0 ≤ b x := hJ₀.mono fun x hx ↦
      mul_nonneg (div_nonneg (zero_le_one.trans hx.1) (Real.sqrt_nonneg _)) (norm_nonneg _)
    have haSq : (fun x ↦ a x^2) =ᵐ[μ] fun x ↦ J n x * ‖u n x‖^2 := by
      filter_upwards [hJ n] with x hx
      simp only [a, mul_pow, Real.sq_sqrt (zero_le_one.trans hx.1)]
    have hbSq : (fun x ↦ b x^2) =ᵐ[μ] T n := by
      filter_upwards [hJ n] with x hx
      simp only [b, T, q, mul_pow, div_pow, Real.sq_sqrt (zero_le_one.trans hx.1)]
    have haInt := integrable_of_bounded_mul_energy (hu n) (hJm n)
      ((hJ n).mono fun x hx ↦ ⟨zero_le_one.trans hx.1,hx.2⟩)
    have haLp : MemLp a 2 μ :=
      (memLp_two_iff_integrable_sq haMeas).mpr (haInt.congr haSq.symm)
    have hbLp : MemLp b 2 μ :=
      (memLp_two_iff_integrable_sq hbMeas).mpr ((hTi n).congr hbSq.symm)
    have habInt := haLp.integrable_mul hbLp
    have hab : ∀ᵐ x ∂μ, a x * b x = J₀ x * (‖u n x‖*‖v x‖) := by
      filter_upwards [hJ n] with x hx
      have hn : Real.sqrt (J n x) ≠ 0 := (Real.sqrt_pos.2 (zero_lt_one.trans_le hx.1)).ne'
      dsimp only [a,b]
      field_simp
    have hMeas : AEStronglyMeasurable (fun x ↦ J₀ x * ⟪u n x,v x⟫_ℝ) μ :=
      hJ₀m.mul ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
        ((hum n).prodMk hvm))
    have hAbs : ∀ᵐ x ∂μ, ‖J₀ x * ⟪u n x,v x⟫_ℝ‖ ≤ a x*b x := by
      filter_upwards [hJ₀, hab] with x hx hxab
      rw [hxab, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hx.1)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (zero_le_one.trans hx.1)
    have hPairInt : Integrable (fun x ↦ J₀ x * ⟪u n x,v x⟫_ℝ) μ :=
      habInt.mono' hMeas hAbs
    have hConj : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hConj ha0 hb0
      (by simpa using haLp) (by simpa using hbLp)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
    rw [integral_congr_ae haSq, integral_congr_ae hbSq] at hCS
    calc
      _ ≤ ∫ x, a x*b x ∂μ := integral_mono_ae hPairInt habInt
        (hAbs.mono fun x hx ↦ (le_abs_self _).trans hx)
      _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hR n))
        (Real.sqrt_nonneg _))
  have hProd : Tendsto (fun n ↦ Real.sqrt (R n) * Real.sqrt (∫ x, T n x ∂μ))
      atTop (𝓝 (Real.sqrt r * Real.sqrt E₀)) :=
    ((Real.continuous_sqrt.tendsto r).comp hr).mul
      ((Real.continuous_sqrt.tendsto E₀).comp hTlim)
  have hFinal := le_of_tendsto_of_tendsto' hPair (hProd.mono_left hl) hCS
  exact sqrt_mul_sqrt_compare hr0 hE₀ hFinal


/-- The lower-semicontinuity theorem for genuine weak convergence of `L²`
classes along a filter refining the sequence filter. -/
theorem weightedTraceEnergy_le_of_weakL2
    (u : ℕ → Lp E 2 μ) (v : Lp E 2 μ) (J : ℕ → X → ℝ) (J₀ : X → ℝ)
    (R : ℕ → ℝ) (r C : ℝ) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hJm : ∀ n, AEStronglyMeasurable (J n) μ) (hJ₀m : AEStronglyMeasurable J₀ μ)
    (hJ : ∀ n, ∀ᵐ x ∂μ, 1 ≤ J n x ∧ J n x ≤ C)
    (hJ₀ : ∀ᵐ x ∂μ, 1 ≤ J₀ x ∧ J₀ x ≤ C)
    (hWeight : ∀ᵐ x ∂μ, Tendsto (fun n ↦ J n x) atTop (𝓝 (J₀ x)))
    (hR : ∀ n, (∫ x, J n x * ‖u n x‖^2 ∂μ) ≤ R n)
    (hr : Tendsto R atTop (𝓝 r))
    (hWeak : ∀ w : Lp E 2 μ, Tendsto (fun n ↦ ⟪u n,w⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ)) :
    (∫ x, J₀ x * ‖v x‖^2 ∂μ) ≤ r := by
  have hum (n : ℕ) := Lp.aestronglyMeasurable (u n)
  have hvm := Lp.aestronglyMeasurable v
  have huv (w : Lp E 2 μ) : Integrable (fun x ↦ ‖w x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  let f : X → E := fun x ↦ J₀ x • v x
  have hfm : AEStronglyMeasurable f μ := hJ₀m.smul hvm
  have hfi : Integrable (fun x ↦ ‖f x‖^2) μ := by
    have hs : AEStronglyMeasurable (fun x ↦ ‖f x‖^2) μ :=
      (continuous_pow 2).comp_aestronglyMeasurable hfm.norm
    apply ((huv v).const_mul (C^2)).mono_nonneg hs
      (Eventually.of_forall fun x ↦ sq_nonneg _)
    filter_upwards [hJ₀] with x hx
    have hh : ‖J₀ x‖ ≤ C := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx.1)] using hx.2
    simp only [f, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (J₀ x)]) (sq_nonneg _)
  have hflp : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hfm).mpr hfi
  let w := hflp.toLp f
  have htest (z : Lp E 2 μ) : ⟪z,w⟫_ℝ = ∫ x, J₀ x * ⟪z x,v x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hflp.coeFn_toLp] with x hx
    rw [show w x = f x from hx, real_inner_smul_right]
  have hself : ⟪v,w⟫_ℝ = ∫ x, J₀ x * ‖v x‖^2 ∂μ := by
    rw [htest]
    simp only [real_inner_self_eq_norm_sq]
  have hPair := hWeak w
  simp_rw [htest] at hPair
  simp_rw [real_inner_self_eq_norm_sq] at hPair
  exact weightedTraceEnergy_le_of_pairing_tendsto
    (fun n x ↦ u n x) v J J₀ R r C hl hum hvm (fun n ↦ huv (u n)) (huv v)
    hJm hJ₀m hJ hJ₀ hWeight hR hr hPair


/-- Smooth traces with bounded weighted energy have a weak `L²` cluster point.
The limit has the limiting surface-area energy bound. The filter is sufficient
for passing the Green and tangential pairings, with no separability premise. -/
theorem exists_weightedTraceEnergy_weak_limit [CompleteSpace E]
    (u : ℕ → Lp E 2 μ) (J : ℕ → X → ℝ) (J₀ : X → ℝ)
    (R : ℕ → ℝ) (r C : ℝ)
    (hJm : ∀ n, AEStronglyMeasurable (J n) μ) (hJ₀m : AEStronglyMeasurable J₀ μ)
    (hJ : ∀ n, ∀ᵐ x ∂μ, 1 ≤ J n x ∧ J n x ≤ C)
    (hJ₀ : ∀ᵐ x ∂μ, 1 ≤ J₀ x ∧ J₀ x ≤ C)
    (hWeight : ∀ᵐ x ∂μ, Tendsto (fun n ↦ J n x) atTop (𝓝 (J₀ x)))
    (hR : ∀ n, (∫ x, J n x * ‖u n x‖^2 ∂μ) ≤ R n)
    (hr : Tendsto R atTop (𝓝 r)) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (v : Lp E 2 μ), l ≤ atTop ∧
      (∀ w : Lp E 2 μ, Tendsto (fun n ↦ ⟪u n,w⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ)) ∧
      (∫ x, J₀ x * ‖v x‖^2 ∂μ) ≤ r := by
  obtain ⟨A, hA⟩ := hr.bddAbove_range
  have hBound (n : ℕ) : ‖u n‖^2 ≤ A := by
    have hqi : Integrable (fun x ↦ ‖u n x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u n))).mp (Lp.memLp _)
    have hJi := integrable_of_bounded_mul_energy hqi (hJm n)
      ((hJ n).mono fun x hx ↦ ⟨zero_le_one.trans hx.1,hx.2⟩)
    have hNorm : ‖u n‖^2 = ∫ x, ‖u n x‖^2 ∂μ := by
      simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) (u n) (u n))
    rw [hNorm]
    refine (integral_mono_ae hqi hJi ((hJ n).mono fun x hx ↦ ?_)).trans
      ((hR n).trans (hA (mem_range_self n)))
    exact le_mul_of_one_le_left (sq_nonneg _) hx.1
  obtain ⟨l, hl₀, v, hl, _, hWeak⟩ := exists_weak_cluster_point u
    (fun n ↦ Real.le_sqrt_of_sq_le (hBound n))
  let _ : l.NeBot := hl₀
  exact ⟨l, hl₀, v, hl, hWeak,
    weightedTraceEnergy_le_of_weakL2 u v J J₀ R r C hl hJm hJ₀m hJ hJ₀ hWeight hR hr hWeak⟩

/-- After the Green and tangent pairings identify weak cluster points with the
physical one-sided gradient, that gradient belongs to `L²` and inherits
the surface-area bound. No prior global `L²` assumption on it is needed. -/
theorem weightedTraceEnergy_le_of_identified_weak_limit [CompleteSpace E]
    (u : ℕ → Lp E 2 μ) (g : X → E) (J : ℕ → X → ℝ) (J₀ : X → ℝ)
    (R : ℕ → ℝ) (r C : ℝ)
    (hJm : ∀ n, AEStronglyMeasurable (J n) μ) (hJ₀m : AEStronglyMeasurable J₀ μ)
    (hJ : ∀ n, ∀ᵐ x ∂μ, 1 ≤ J n x ∧ J n x ≤ C)
    (hJ₀ : ∀ᵐ x ∂μ, 1 ≤ J₀ x ∧ J₀ x ≤ C)
    (hWeight : ∀ᵐ x ∂μ, Tendsto (fun n ↦ J n x) atTop (𝓝 (J₀ x)))
    (hR : ∀ n, (∫ x, J n x * ‖u n x‖^2 ∂μ) ≤ R n)
    (hr : Tendsto R atTop (𝓝 r))
    (hIdentify : ∀ (l : Filter ℕ) (_ : l.NeBot) (v : Lp E 2 μ), l ≤ atTop →
      (∀ w : Lp E 2 μ, Tendsto (fun n ↦ ⟪u n,w⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ)) →
      (v : X → E) =ᵐ[μ] g) :
    MemLp g 2 μ ∧ (∫ x, J₀ x * ‖g x‖^2 ∂μ) ≤ r ∧ (∫ x, ‖g x‖^2 ∂μ) ≤ r := by
  obtain ⟨l, hl₀, v, hl, hWeak, hEnergy⟩ :=
    exists_weightedTraceEnergy_weak_limit u J J₀ R r C hJm hJ₀m hJ hJ₀ hWeight hR hr
  have hEq := hIdentify l hl₀ v hl hWeak
  have hg : MemLp g 2 μ := (Lp.memLp v).ae_eq hEq
  have hEnergyEq : (∫ x, J₀ x * ‖v x‖^2 ∂μ) = ∫ x, J₀ x * ‖g x‖^2 ∂μ :=
    integral_congr_ae (hEq.mono fun x hx ↦ congrArg (fun y : E ↦ J₀ x * ‖y‖^2) hx)
  have hBound : (∫ x, J₀ x * ‖g x‖^2 ∂μ) ≤ r := hEnergyEq ▸ hEnergy
  have hqi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hJi := integrable_of_bounded_mul_energy hqi hJ₀m
    (hJ₀.mono fun x hx ↦ ⟨zero_le_one.trans hx.1,hx.2⟩)
  exact ⟨hg, hBound, (integral_mono_ae hqi hJi (hJ₀.mono fun x hx ↦
    le_mul_of_one_le_left (sq_nonneg _) hx.1)).trans hBound⟩


/-- Exhausting a graph trace by cutoffs whose error goes to zero preserves
the full energy budget. Integrability of the uncut energy follows from
Fatou's lemma, so this does not presuppose an `L²` edge trace. -/
theorem traceEnergy_le_of_cutoff_exhaustion
    {e : X → ℝ} (hem : AEMeasurable e μ) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (χ : ℕ → X → ℝ) (hχ : ∀ n, ∀ᵐ x ∂μ, 0 ≤ χ n x)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    {B : ℝ} (hB : 0 ≤ B) (err : ℕ → ℝ) (hErr : Tendsto err atTop (𝓝 0))
    (hInt : ∀ n, Integrable (fun x ↦ χ n x * e x) μ)
    (hBud : ∀ n, (∫ x, χ n x * e x ∂μ) ≤ B + err n) :
    Integrable e μ ∧ (∫ x, e x ∂μ) ≤ B := by
  let f := fun n x ↦ ENNReal.ofReal (χ n x * e x)
  have hf (n : ℕ) : AEMeasurable (f n) μ := (hInt n).aemeasurable.ennreal_ofReal
  have hLim : (fun x ↦ liminf (fun n ↦ f n x) atTop) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (e x)) := by
    filter_upwards [hχlim] with x hx
    have h : Tendsto (fun n ↦ χ n x * e x) atTop (𝓝 (e x)) := by
      simpa only [one_mul] using hx.mul_const (e x)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq
  have hCut (n : ℕ) : (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal (B + err n) := by
    have hPos : ∀ᵐ x ∂μ, 0 ≤ χ n x * e x := by
      filter_upwards [hχ n, he] with x hχx hx
      exact mul_nonneg hχx hx
    rw [show (fun x ↦ f n x) = (fun x ↦ ENNReal.ofReal (χ n x * e x)) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal (hInt n) hPos]
    exact ENNReal.ofReal_le_ofReal (hBud n)
  have hBudget : Tendsto (fun n ↦ ENNReal.ofReal (B + err n)) atTop
      (𝓝 (ENNReal.ofReal B)) := by
    have h := (tendsto_const_nhds (x := B)).add hErr
    simpa only [add_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h
  have hI : (∫⁻ x, ENNReal.ofReal (e x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ := (lintegral_congr_ae hLim).symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hf
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (B + err n)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hCut)
      _ = ENNReal.ofReal B := hBudget.liminf_eq
  have heInt : Integrable e μ :=
    (integrable_toReal_of_lintegral_ne_top hem.ennreal_ofReal
      (hI.trans_lt ENNReal.ofReal_lt_top).ne).congr
    (he.mono fun x hx ↦ ENNReal.toReal_ofReal hx)
  rw [← ofReal_integral_eq_lintegral_ofReal heInt he] at hI
  exact ⟨heInt, (ENNReal.ofReal_le_ofReal_iff hB).mp hI⟩

#print axioms weightedTraceEnergy_le_of_pairing_tendsto
#print axioms weightedTraceEnergy_le_of_weakL2
#print axioms exists_weightedTraceEnergy_weak_limit
#print axioms weightedTraceEnergy_le_of_identified_weak_limit
#print axioms traceEnergy_le_of_cutoff_exhaustion

end

end ABG4.Rellich
