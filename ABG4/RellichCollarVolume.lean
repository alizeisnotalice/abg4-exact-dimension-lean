module

public import ABG4.RellichEdgeFluxVanishing
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Squared-value leakage on edge and vertex collars

These estimates use actual Lebesgue volume. A wedge value estimate on an
edge tube and a positive Hölder value estimate on a vertex ball imply the
volume hypothesis for the collar Caccioppoli bound.
-/

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- A disc cross section produces the exact factor `π * (A * ρ)^2`.
The longitudinal power may have any sign before integration. -/
theorem tube_value_leakage_bound {A ρ R α β C : ℝ} (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {u : ℂ × ℝ → ℝ} (hu : Continuous u)
    (hU : ∀ w ∈ closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R,
      (u w)^2 ≤ C * ρ^(2*α) * (w.2)^(2*β-2*α)) :
    (∫ w in closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R, (u w)^2) / ρ^3 ≤
      (Real.pi * A^2 * C) *
        (ρ^(2*α-1) * ∫ t in ρ..R, t^(2*β-2*α)) := by
  let D := closedBall (0 : ℂ) (A*ρ)
  let T := Icc ρ R
  let g := fun t : ℝ ↦ C * ρ^(2*α) * t^(2*β-2*α)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hT : IsCompact T := isCompact_Icc
  have hB := hD.prod hT
  have hg : ContinuousOn g T := continuousOn_const.mul
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hρ.trans_le ht.1).ne')
  have hgi : IntegrableOn (fun w : ℂ × ℝ ↦ g w.2) (D ×ˢ T) := by
    exact (hg.comp continuous_snd.continuousOn (fun _ (hw : _ ∈ D ×ˢ T) ↦ hw.2)).integrableOn_compact hB
  have hui : IntegrableOn (fun w ↦ (u w)^2) (D ×ˢ T) :=
    (hu.pow 2).continuousOn.integrableOn_compact hB
  have hBnd : (∫ w in D ×ˢ T, (u w)^2) ≤ ∫ w in D ×ˢ T, g w.2 :=
    setIntegral_mono_on hui hgi hB.measurableSet hU
  have hProd : (∫ w in D ×ˢ T, g w.2) = volume.real D * ∫ t in T, g t := by
    rw [Measure.volume_eq_prod]
    simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using
      (setIntegral_prod_mul (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℝ))
        (fun _ : ℂ ↦ (1 : ℝ)) g D T)
  have hVol : (volume : Measure ℂ).real D = Real.pi * (A*ρ)^2 := by
    dsimp [D, Measure.real]
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg hA hρ.le)]
    simp [mul_comm]
  rw [hProd,hVol] at hBnd
  have hG : (∫ t in T, g t) =
      C * ρ^(2*α) * ∫ t in ρ..R, t^(2*β-2*α) := by
    change (∫ t in Icc ρ R, C * ρ^(2*α) * t^(2*β-2*α)) = _
    rw [integral_const_mul, intervalIntegral.integral_of_le hρR, integral_Icc_eq_integral_Ioc]
  rw [hG] at hBnd
  refine (div_le_div_of_nonneg_right hBnd (by positivity)).trans_eq ?_
  have hp : ρ^(2*α) = ρ^(2*α-1) * ρ := by
    calc
      _ = ρ ^ ((2*α-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hρ, Real.rpow_one]
  rw [hp]
  field_simp

/-- Longitudinal endpoint powers are the only conditions needed for the
edge-tube squared-value bound to be little-o of the cubic radius. -/
theorem tendsto_tube_value_leakage {A R α β C : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hα : 1/2 < α) (hβ : 0 < β)
    {u : ℂ × ℝ → ℝ} (hu : Continuous u)
    (hU : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ w ∈ closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R,
        (u w)^2 ≤ C * ρ^(2*α) * (w.2)^(2*β-2*α)) :
    Tendsto (fun ρ ↦ (∫ w in closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R, (u w)^2) / ρ^3)
      (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hCut : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < R :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hR
  apply squeeze_zero'
  · filter_upwards [hp] with ρ hρ
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  · filter_upwards [hp,hCut,hU] with ρ hρ hρR huρ
    exact tube_value_leakage_bound hA hρ hρR.le hu huρ
  · simpa only [mul_zero] using (tendsto_edgeTubePowerFlux hα hβ hR).const_mul (Real.pi*A^2*C)

/-- A positive vertex exponent makes the squared-value integral in a
three-dimensional vertex ball little-o of the cubic radius. -/
theorem tendsto_vertex_value_leakage {A β C : ℝ}
    (hA : 0 ≤ A) (hβ : 0 < β)
    (a : EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : Continuous u)
    (hU : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ w ∈ closedBall a (A*ρ), (u w)^2 ≤ C * ρ^(2*β)) :
    Tendsto (fun ρ ↦ (∫ w in closedBall a (A*ρ), (u w)^2) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hUp : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (∫ w in closedBall a (A*ρ), (u w)^2) / ρ^3 ≤
        (Real.pi * 4 / 3 * (A^3 * C)) * ρ^(2*β) := by
    filter_upwards [hp,hU] with ρ hρ hBound
    let B := closedBall a (A*ρ)
    have hB : IsCompact B := isCompact_closedBall _ _
    have hui : IntegrableOn (fun w ↦ (u w)^2) B :=
      (hu.pow 2).continuousOn.integrableOn_compact hB
    have hci : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ C * ρ^(2*β)) B :=
      continuous_const.continuousOn.integrableOn_compact hB
    have hVol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real B =
        (A*ρ)^3 * (Real.pi * 4 / 3) := by
      dsimp [B,Measure.real]
      rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (mul_nonneg hA hρ.le), ENNReal.toReal_ofReal (by positivity)]
    have hBase : (∫ w in B, (u w)^2) ≤ (A*ρ)^3 * (Real.pi * 4 / 3) * (C * ρ^(2*β)) := by
      have h := setIntegral_mono_on hui hci hB.measurableSet hBound
      rw [setIntegral_const, smul_eq_mul, hVol] at h
      exact h
    refine (div_le_div_of_nonneg_right hBase (by positivity)).trans_eq ?_
    field_simp
  have hPow : Tendsto (fun ρ : ℝ ↦ ρ^(2*β)) (𝓝[>] 0) (𝓝 0) := by
    have hPos : 0 < 2*β := by positivity
    simpa only [ContinuousWithinAt, Real.zero_rpow hPos.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hPos.le)).continuousWithinAt (s := Ioi 0)
  refine squeeze_zero' (hp.mono fun ρ hρ ↦ div_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) hUp ?_
  simpa only [mul_zero] using hPow.const_mul (Real.pi * 4 / 3 * (A^3 * C))

/-- The same edge-tube volume estimate holds in a rigid physical chart
whose area and length coordinates preserve volume. -/
theorem tendsto_physical_tube_value_leakage {E : Type*}
    [TopologicalSpace E] [MeasureSpace E] [BorelSpace E]
    (e : ℂ × ℝ ≃ₜ E) (he : MeasurePreserving e)
    {A R α β C : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hα : 1/2 < α) (hβ : 0 < β)
    {u : E → ℝ} (hu : Continuous u)
    (hU : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ w ∈ closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R,
        (u (e w))^2 ≤ C * ρ^(2*α) * (w.2)^(2*β-2*α)) :
    Tendsto (fun ρ ↦ (∫ y in e '' (closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R), (u y)^2) / ρ^3)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_tube_value_leakage hA hR hα hβ (hu.comp e.continuous) hU).congr ?_
  intro ρ
  rw [he.setIntegral_image_emb e.measurableEmbedding]
  rfl

/-- Nonnegative collar integrals inherit the sum of the estimates on
a finite covering even when the edge and vertex neighborhoods overlap. -/
theorem tendsto_value_leakage_of_finite_cover {E ι : Type*}
    [MeasurableSpace E] [Fintype ι] {μ : Measure E}
    {f : E → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (S : ℝ → Set E) (T : ι → ℝ → Set E)
    (hcover : ∀ᶠ ρ : ℝ in 𝓝[>] 0, S ρ ⊆ ⋃ i, T i ρ)
    (hSm : ∀ᶠ ρ : ℝ in 𝓝[>] 0, MeasurableSet (S ρ))
    (hTm : ∀ i, ∀ᶠ ρ : ℝ in 𝓝[>] 0, MeasurableSet (T i ρ))
    (hI : ∀ i, ∀ᶠ ρ : ℝ in 𝓝[>] 0, IntegrableOn f (T i ρ) μ)
    (hLim : ∀ i, Tendsto (fun ρ ↦ (∫ x in T i ρ, f x ∂μ) / ρ^3) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ ↦ (∫ x in S ρ, f x ∂μ) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  have hρ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hBound : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∫ x in S ρ, f x ∂μ) / ρ^3 ≤
      ∑ i, (∫ x in T i ρ, f x ∂μ) / ρ^3 := by
    filter_upwards [hρ,hcover,hSm,eventually_all.mpr hTm,eventually_all.mpr hI] with
      ρ hρ' hCov hS' hTm' hI'
    classical
    let g (i : ι) := (T i ρ).indicator f
    have hG (i : ι) : Integrable (g i) μ := (hI' i).integrable_indicator (hTm' i)
    have hSum : Integrable (fun x ↦ ∑ i, g i x) μ := integrable_finsetSum _ fun i _ ↦ hG i
    have hgn (i : ι) (x : E) : 0 ≤ g i x := indicator_nonneg (fun y _ ↦ hf₀ y) x
    have hb (x : E) : (S ρ).indicator f x ≤ ∑ i, g i x := by
      by_cases hs : x ∈ S ρ
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov hs)
        have hh : (S ρ).indicator f x = g i x := by
          simp only [g,indicator_of_mem hs,indicator_of_mem hi]
        rw [hh]
        exact Finset.single_le_sum (fun j _ ↦ hgn j x) (Finset.mem_univ i)
      · rw [indicator_of_notMem hs]
        exact Finset.sum_nonneg fun i _ ↦ hgn i x
    have hs : Integrable ((S ρ).indicator f) μ := hSum.mono_nonneg (hf.indicator hS').aestronglyMeasurable
      (ae_of_all _ <| indicator_nonneg (fun x _ ↦ hf₀ x)) (ae_of_all _ hb)
    have hB := integral_mono hs hSum hb
    rw [integral_indicator hS', integral_finsetSum _ fun i _ ↦ hG i] at hB
    have hE (i : ι) : (∫ x, g i x ∂μ) = ∫ x in T i ρ, f x ∂μ :=
      integral_indicator (hTm' i)
    simp only [hE] at hB
    exact (div_le_div_of_nonneg_right hB (by positivity)).trans_eq (Finset.sum_div _ _ _)
  refine squeeze_zero' (hρ.mono fun ρ hp ↦ div_nonneg (integral_nonneg hf₀) (by positivity))
    hBound ?_
  simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hLim i)

#print axioms tube_value_leakage_bound
#print axioms tendsto_tube_value_leakage
#print axioms tendsto_vertex_value_leakage
#print axioms tendsto_physical_tube_value_leakage
#print axioms tendsto_value_leakage_of_finite_cover

end
end ABG4.Rellich
