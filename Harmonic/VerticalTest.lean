module

public import Harmonic.GaussianGenerator
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertical test functions for planar entrance

The entrance profile has curvature a nonnegative probability density on
the unit interval. Below the entrance plane it is affine, with slope `-1`.
A cutoff below the floor gives a bounded test with bounded third derivatives.
-/

open MeasureTheory Set Filter
open scoped Laplacian Topology BigOperators ENNReal

public section

namespace Harmonic

noncomputable section

private theorem hasDerivAt_glued_le {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hv : f a = g a) (hd : f' a = g' a) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ a then f s else g s) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with ht | rfl | ht
  · rw [ite_eq_left ht.le]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ite_eq_left (mem_Iio.mp hs).le
  · rw [ite_eq_left le_rfl]
    have hLeft : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Iic t) t :=
      (hf t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hRight : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Ici t) t := by
      refine ((hg t).congr_deriv hd.symm).hasDerivWithinAt.congr ?_
        ((ite_eq_left le_rfl).trans hv)
      intro s hs
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs
      · simpa only [ite_eq_left le_rfl] using hv
      · exact ite_eq_right (not_le.mpr hs)
    have hUnion := hLeft.union hRight
    rw [Iic_union_Ici] at hUnion
    exact hasDerivWithinAt_univ.mp hUnion
  · rw [ite_eq_right (not_le.mpr ht)]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))

private def threePieces (f g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then f t else if t ≤ 1 then g t else h t

private theorem hasDerivAt_threePieces {f g h f' g' h' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t)
    (hv₀ : f 0 = g 0) (hd₀ : f' 0 = g' 0) (hv₁ : g 1 = h 1) (hd₁ : g' 1 = h' 1)
    (t : ℝ) : HasDerivAt (threePieces f g h) (threePieces f' g' h' t) t := by
  have hP := hasDerivAt_glued_le (a := 0) hf (hasDerivAt_glued_le hg hh hv₁ hd₁)
    (by simpa using hv₀) (by simpa using hd₀) t
  have hPiece {F G H : ℝ → ℝ} (h₀ : F 0 = G 0) (s : ℝ) :
      (if s ≤ 0 then F s else if s ≤ 1 then G s else H s) = threePieces F G H s := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · simp [threePieces, hs, hs.le]
    · simpa [threePieces] using h₀
    · simp [threePieces, hs.not_ge, hs.not_gt]
  convert hP using 1
  · exact funext fun s ↦ (hPiece hv₀ s).symm
  · exact (hPiece hd₀ t).symm

/-- The density of the vertically averaged entrance measure. -/
@[expose] def entranceDensity (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t ≤ 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0

/-- The twice-integrated entrance density, affine below the plane and zero above the strip. -/
@[expose] def entrancePotential (t : ℝ) : ℝ :=
  if t < 0 then 1 / 2 - t else
    if t ≤ 1 then 1 / 2 - t + (5 / 2) * t ^ 4 - 3 * t ^ 5 + t ^ 6 else 0

private def entrancePotentialDerivative : ℝ → ℝ :=
  threePieces (fun _ ↦ -1) (fun t ↦ -1 + 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) (fun _ ↦ 0)

private theorem hasDerivAt_entrancePotential (t : ℝ) :
    HasDerivAt entrancePotential (entrancePotentialDerivative t) t := by
  change HasDerivAt (threePieces (fun t ↦ 1 / 2 - t)
    (fun t ↦ 1 / 2 - t + (5 / 2) * t ^ 4 - 3 * t ^ 5 + t ^ 6) (fun _ ↦ 0))
    (entrancePotentialDerivative t) t
  apply hasDerivAt_threePieces
  · intro s
    simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
  · intro s
    have h := ((((hasDerivAt_id s).const_sub (1 / 2 : ℝ)).add
      (((hasDerivAt_id s).pow 4).const_mul (5 / 2 : ℝ))).sub
      (((hasDerivAt_id s).pow 5).const_mul 3)).add ((hasDerivAt_id s).pow 6)
    convert h using 1
    · rfl
    · dsimp; ring
  · exact fun s ↦ hasDerivAt_const s 0
  all_goals norm_num

private theorem hasDerivAt_entrancePotentialDerivative (t : ℝ) :
    HasDerivAt entrancePotentialDerivative (entranceDensity t) t := by
  change HasDerivAt entrancePotentialDerivative
    (threePieces (fun _ ↦ 0) (fun t ↦ 30 * t ^ 2 * (1 - t) ^ 2) (fun _ ↦ 0) t) t
  apply hasDerivAt_threePieces
  · exact fun s ↦ hasDerivAt_const s (-1)
  · intro s
    have h := (((((hasDerivAt_id s).pow 3).const_mul (10 : ℝ)).const_add (-1)).sub
      (((hasDerivAt_id s).pow 4).const_mul 15)).add (((hasDerivAt_id s).pow 5).const_mul 6)
    convert h using 1
    · rfl
    · dsimp; ring
  · exact fun s ↦ hasDerivAt_const s 0
  all_goals norm_num

private theorem hasDerivAt_entranceDensity (t : ℝ) :
    HasDerivAt entranceDensity
      (threePieces (fun _ ↦ 0) (fun s ↦ 60 * s * (1 - s) * (1 - 2 * s)) (fun _ ↦ 0) t) t := by
  change HasDerivAt (threePieces (fun _ ↦ 0) (fun t ↦ 30 * t ^ 2 * (1 - t) ^ 2) (fun _ ↦ 0))
    (threePieces (fun _ ↦ 0) (fun s ↦ 60 * s * (1 - s) * (1 - 2 * s)) (fun _ ↦ 0) t) t
  apply hasDerivAt_threePieces
  · exact fun s ↦ hasDerivAt_const s 0
  · intro s
    have h := ((((hasDerivAt_id s).pow 2).const_mul (30 : ℝ)).mul
      (((hasDerivAt_id s).const_sub 1).pow 2))
    convert h using 1
    · rfl
    · dsimp; ring
  · exact fun s ↦ hasDerivAt_const s 0
  all_goals norm_num

theorem continuous_entranceDensity : Continuous entranceDensity :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_entranceDensity t).continuousAt

theorem entrancePotential_contDiff : ContDiff ℝ 3 entrancePotential := by
  change ContDiff ℝ ((1 + 1) + 1) entrancePotential
  rw [contDiff_succ_iff_deriv, show deriv entrancePotential = entrancePotentialDerivative from
    funext fun t ↦ (hasDerivAt_entrancePotential t).deriv, contDiff_succ_iff_deriv,
    show deriv entrancePotentialDerivative = entranceDensity from
    funext fun t ↦ (hasDerivAt_entrancePotentialDerivative t).deriv, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_entrancePotential t).differentiableAt, by simp, ?_⟩
  refine ⟨fun t ↦ (hasDerivAt_entrancePotentialDerivative t).differentiableAt, by simp, ?_⟩
  refine ⟨fun t ↦ (hasDerivAt_entranceDensity t).differentiableAt, ?_⟩
  have hForm : deriv entranceDensity = fun t ↦ 60 * max t 0 * max (1 - t) 0 * (1 - 2 * t) := by
    funext t
    rw [(hasDerivAt_entranceDensity t).deriv]
    by_cases ht : t < 0
    · simp [threePieces, ht, max_eq_right ht.le]
    by_cases hu : t ≤ 1
    · simp [threePieces, ht, hu, max_eq_left (not_lt.mp ht)]
    · simp [threePieces, ht, hu, max_eq_right (sub_nonpos.mpr (le_of_not_ge hu))]
  rw [hForm]
  fun_prop

theorem entrancePotential_second_deriv : iteratedDeriv 2 entrancePotential = entranceDensity := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv entrancePotential = entrancePotentialDerivative
    from funext fun t ↦ (hasDerivAt_entrancePotential t).deriv]
  exact funext fun t ↦ (hasDerivAt_entrancePotentialDerivative t).deriv

theorem entranceDensity_nonneg (t : ℝ) : 0 ≤ entranceDensity t := by
  unfold entranceDensity
  split_ifs <;> positivity

theorem entranceDensity_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    entranceDensity t = 0 := by
  unfold entranceDensity
  by_cases h0 : t < 0
  · simp [h0]
  by_cases h1 : t ≤ 1
  · simp only [h0, ite_false, h1, ite_true]
    rcases not_and_or.mp ht with ht0 | ht1
    · have : t = 0 := le_antisymm (le_of_not_gt ht0) (le_of_not_gt h0)
      simp [this]
    · have : t = 1 := le_antisymm h1 (le_of_not_gt ht1)
      simp [this]
  · simp [h0, h1]

theorem support_entranceDensity : Function.support entranceDensity ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  by_contra h
  exact ht (entranceDensity_eq_zero_of_not_mem h)

theorem hasCompactSupport_entranceDensity : HasCompactSupport entranceDensity := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  exact support_entranceDensity.trans Ioo_subset_Icc_self

/-- The smearing of entrance heights has total mass one. -/
theorem integral_entranceDensity : ∫ t : ℝ, entranceDensity t = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
      (support_entranceDensity.trans Ioo_subset_Ioc_self),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      hasDerivAt_entrancePotentialDerivative t)]
  · norm_num [entrancePotentialDerivative, threePieces]
  · exact continuous_entranceDensity.intervalIntegrable 0 1


/-- The entrance height density as a nonnegative integrand. -/
theorem lintegral_entranceDensity : ∫⁻ t : ℝ, ENNReal.ofReal (entranceDensity t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (continuous_entranceDensity.integrable_of_hasCompactSupport hasCompactSupport_entranceDensity)
      (Eventually.of_forall entranceDensity_nonneg), integral_entranceDensity, ENNReal.ofReal_one]

theorem entrancePotential_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    entrancePotential t = 1 / 2 - t := by
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [entrancePotential, h]
  · norm_num [entrancePotential]

theorem entrancePotential_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    entrancePotential t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | h
  · norm_num [entrancePotential]
  · simp [entrancePotential, show ¬ t < 0 by linarith, h.not_ge]

theorem entrancePotential_antitone : Antitone entrancePotential := by
  refine antitone_of_deriv_nonpos (entrancePotential_contDiff.differentiable (by norm_num))
    (fun t ↦ ?_)
  rw [(hasDerivAt_entrancePotential t).deriv]
  dsimp [entrancePotentialDerivative, threePieces]
  split_ifs with h₀ h₁
  · norm_num
  · rw [show -(1 : ℝ) + 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
        -((1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1)) by ring]
    exact neg_nonpos.mpr (mul_nonneg (pow_nonneg (sub_nonneg.mpr h₁) 3)
      (by have ht : 0 ≤ t := le_of_not_gt h₀; positivity))
  · exact le_rfl

theorem entrancePotential_nonneg (t : ℝ) : 0 ≤ entrancePotential t := by
  rcases le_or_gt t 1 with ht | ht
  · rw [← entrancePotential_of_one_le (t := 1) le_rfl]
    exact entrancePotential_antitone ht
  · rw [entrancePotential_of_one_le ht.le]

theorem entrancePotential_le {H t : ℝ} (hH : 0 ≤ H) (ht : -H ≤ t) :
    entrancePotential t ≤ 1 / 2 + H := by
  calc
    entrancePotential t ≤ entrancePotential (-H) := entrancePotential_antitone ht
    _ = 1 / 2 + H := by rw [entrancePotential_of_nonpos (neg_nonpos.mpr hH), sub_neg_eq_add]

/-- A compactly supported vertical test that agrees with the potential above the floor. -/
@[expose] def boundedEntrancePotential (H t : ℝ) : ℝ :=
  Real.smoothTransition (t + H + 2) * entrancePotential t

theorem boundedEntrancePotential_eq (H t : ℝ) (ht : -H ≤ t) :
    boundedEntrancePotential H t = entrancePotential t := by
  rw [boundedEntrancePotential, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem boundedEntrancePotential_contDiff (H : ℝ) : ContDiff ℝ 3 (boundedEntrancePotential H) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul entrancePotential_contDiff

theorem hasCompactSupport_boundedEntrancePotential (H : ℝ) :
    HasCompactSupport (boundedEntrancePotential H) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -H - 2) (b := 1))
  intro t ht
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact ht (by simp [boundedEntrancePotential,
      Real.smoothTransition.zero_of_nonpos (show t + H + 2 ≤ 0 by linarith)])
  · by_contra! h
    exact ht (by simp [boundedEntrancePotential, entrancePotential_of_one_le h.le])

theorem boundedEntrancePotential_second_deriv (H t : ℝ) (ht : -H ≤ t) :
    iteratedDeriv 2 (boundedEntrancePotential H) t = entranceDensity t := by
  have hLocal : boundedEntrancePotential H =ᶠ[𝓝 t] entrancePotential := by
    filter_upwards [Ioi_mem_nhds (a := -H - 1) (show -H - 1 < t by linarith)] with s hs
    rw [boundedEntrancePotential, Real.smoothTransition.one_of_one_le (by
      have hs' : -H - 1 < s := hs
      linarith), one_mul]
  rw [iteratedDeriv_eq_iteratedFDeriv, (hLocal.iteratedFDeriv ℝ 2).eq_of_nhds,
    ← iteratedDeriv_eq_iteratedFDeriv, entrancePotential_second_deriv]

/-- The Laplacian of a function of just one standard coordinate is its scalar second derivative. -/
theorem laplacian_comp_coordinate {n : ℕ} (i : Fin n) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Ambient n) : (Δ (fun x : Ambient n ↦ f (x.ofLp i))) z = iteratedDeriv 2 f (z.ofLp i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let p : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  change (Δ (f ∘ p)) z = iteratedDeriv 2 f (p z)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ p) b,
    iteratedDeriv_eq_iteratedFDeriv]
  dsimp only
  rw [p.iteratedFDeriv_comp_right hf z (i := 2) le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hb (j : Fin n) : p (b j) = if i = j then 1 else 0 := by
    change (b j).ofLp i = _
    rw [show b j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply _ _ j]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · congr 1
    ext k
    fin_cases k <;> simp [hb]
  · intro j _ hj
    apply ContinuousMultilinearMap.map_coord_zero (i := 0)
    simp [hb, Ne.symm hj]
  · simp

theorem laplacian_entrancePotential_last {n : ℕ} (z : Ambient (n + 1)) :
    (Δ (fun x : Ambient (n + 1) ↦ entrancePotential (x.ofLp (Fin.last n)))) z =
      entranceDensity (z.ofLp (Fin.last n)) := by
  rw [laplacian_comp_coordinate (Fin.last n)
    (entrancePotential_contDiff.of_le (by norm_num)), entrancePotential_second_deriv]

theorem laplacian_boundedEntrancePotential_last {n : ℕ} (H : ℝ) (z : Ambient (n + 1))
    (hz : -H ≤ z.ofLp (Fin.last n)) :
    (Δ (fun x : Ambient (n + 1) ↦ boundedEntrancePotential H (x.ofLp (Fin.last n)))) z =
      entranceDensity (z.ofLp (Fin.last n)) := by
  rw [laplacian_comp_coordinate (Fin.last n)
    ((boundedEntrancePotential_contDiff H).of_le (by norm_num))]
  exact boundedEntrancePotential_second_deriv H _ hz

theorem boundedEntrancePotential_last_contDiff (n : ℕ) (H : ℝ) :
    ContDiff ℝ 3 (fun x : Ambient (n + 1) ↦ boundedEntrancePotential H (x.ofLp (Fin.last n))) :=
  (boundedEntrancePotential_contDiff H).comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff

theorem boundedEntrancePotential_last_bounds (n : ℕ) (H : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Ambient (n + 1),
      |boundedEntrancePotential H (z.ofLp (Fin.last n))| ≤ R ∧
      ‖iteratedFDeriv ℝ 3 (fun x : Ambient (n + 1) ↦
        boundedEntrancePotential H (x.ofLp (Fin.last n))) z‖ ≤ R := by
  let p : Ambient (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
  let f := boundedEntrancePotential H
  have hf : ContDiff ℝ 3 f := boundedEntrancePotential_contDiff H
  have hfc : HasCompactSupport f := hasCompactSupport_boundedEntrancePotential H
  obtain ⟨R₀, hR₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have h₃ : Continuous (iteratedFDeriv ℝ 3 f) := hf.continuous_iteratedFDeriv le_rfl
  obtain ⟨R₃, hR₃⟩ := h₃.bounded_above_of_compact_support (hfc.iteratedFDeriv 3)
  have hProj : ‖p‖ ≤ 1 :=
    p.opNorm_le_bound zero_le_one fun x ↦ by
      simpa [p] using PiLp.norm_apply_le x (Fin.last n)
  refine ⟨max R₀ R₃, le_max_of_le_left ((norm_nonneg _).trans (hR₀ 0)), fun z ↦ ⟨?_, ?_⟩⟩
  · change |f (p z)| ≤ _
    simpa only [Real.norm_eq_abs] using (hR₀ (p z)).trans (le_max_left R₀ R₃)
  · change ‖iteratedFDeriv ℝ 3 (f ∘ p) z‖ ≤ _
    rw [p.iteratedFDeriv_comp_right hf z (i := 3) le_rfl]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3 f (p z)‖ * ∏ _ : Fin 3, ‖p‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ 3 f (p z)‖ := by
        conv_rhs => rw [← mul_one ‖iteratedFDeriv ℝ 3 f (p z)‖]
        gcongr
        simp [pow_le_one₀ (norm_nonneg p) hProj]
      _ ≤ max R₀ R₃ := (hR₃ (p z)).trans (le_max_right R₀ R₃)

/-- The generator of the bounded vertical test is globally bounded. -/
theorem boundedEntrancePotential_last_laplacian_bound (n : ℕ) (H : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z : Ambient (n + 1),
      |(Δ (fun x : Ambient (n + 1) ↦ boundedEntrancePotential H (x.ofLp (Fin.last n)))) z / 2|
        ≤ G := by
  let f := boundedEntrancePotential H
  have hf : ContDiff ℝ 2 f := (boundedEntrancePotential_contDiff H).of_le (by norm_num)
  have hc : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv le_rfl
  obtain ⟨G, hG⟩ := hc.bounded_above_of_compact_support
    ((hasCompactSupport_boundedEntrancePotential H).iteratedFDeriv 2)
  refine ⟨G / 2, div_nonneg ((norm_nonneg _).trans (hG 0)) (by norm_num), fun z ↦ ?_⟩
  rw [laplacian_comp_coordinate (Fin.last n) hf, iteratedDeriv_eq_iteratedFDeriv, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 f (z.ofLp (Fin.last n))‖ := by
      simpa only [norm_one, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ 2 f (z.ofLp (Fin.last n))).le_opNorm (fun _ ↦ (1 : ℝ))
    _ ≤ G := hG _

private theorem integral_mul_hessian_coord {n : ℕ} {f g : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) (v : Ambient n) :
    (∫ z, f z * iteratedFDeriv ℝ 2 g z ![v, v]) =
      ∫ z, iteratedFDeriv ℝ 2 f z ![v, v] * g z := by
  let D : (Ambient n → ℝ) → Ambient n → ℝ := fun a z ↦ fderiv ℝ a z v
  have hD {a : Ambient n → ℝ} (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (D a) :=
    (ha.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hD₂ {a : Ambient n → ℝ} (ha : ContDiff ℝ 2 a) (z : Ambient n) :
      D (D a) z = iteratedFDeriv ℝ 2 a z ![v, v] := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ a) := ha.fderiv_right (by norm_num)
    change fderiv ℝ (fun x ↦ fderiv ℝ a x v) z v = _
    rw [fderiv_clm_apply ((ContDiff.differentiable h₁ (by norm_num)) z) (differentiableAt_const v),
      iteratedFDeriv_two_apply]
    simp
  have hDc : HasCompactSupport (D f) := hfc.fderiv_apply ℝ v
  have hInt₁ : Integrable (fun z ↦ D f z * D g z) :=
    ((hD hf).continuous.mul (hD hg).continuous).integrable_of_hasCompactSupport hDc.mul_right
  have hInt₂ : Integrable (fun z ↦ f z * D (D g) z) := by
    simp_rw [hD₂ hg]
    exact (hf.continuous.mul ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 2 ↦ Ambient n) ℝ ![v,v]).continuous.comp
        (hg.continuous_iteratedFDeriv le_rfl))).integrable_of_hasCompactSupport hfc.mul_right
  have hInt₃ : Integrable (fun z ↦ D (D f) z * g z) := by
    simp_rw [hD₂ hf]
    have hs : HasCompactSupport (fun z ↦ iteratedFDeriv ℝ 2 f z ![v, v]) := by
      change HasCompactSupport ((fun A ↦ A ![v,v]) ∘ iteratedFDeriv ℝ 2 f)
      exact (hfc.iteratedFDeriv 2).comp_left (by simp)
    exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ ![v,v]).continuous.comp
      (hf.continuous_iteratedFDeriv le_rfl)).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right
  have hL := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := D g) (v := v) hInt₁ hInt₂
    ((hf.continuous.mul (hD hg).continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun x _ ↦ (ContDiff.differentiable hf (by norm_num)) x)
    (fun x _ ↦ (ContDiff.differentiable (hD hg) (by norm_num)) x)
  have hR := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := D f) (g := g) (v := v) hInt₃ hInt₁
    (((hD hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport hDc.mul_right)
    (fun x _ ↦ (ContDiff.differentiable (hD hf) (by norm_num)) x)
    (fun x _ ↦ (ContDiff.differentiable hg (by norm_num)) x)
  have h := hL.trans (congrArg Neg.neg hR)
  change (∫ z, f z * D (D g) z) = - -∫ z, D (D f) z * g z at h
  simpa only [neg_neg, hD₂ hf, hD₂ hg] using h

/-- The Euclidean Laplacian is self-adjoint on a pair of `C²` functions if one has compact support. -/
theorem integral_mul_laplacian_eq {n : ℕ} {f g : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    (∫ z, f z * (Δ g) z) = ∫ z, (Δ f) z * g z := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b, Finset.mul_sum, Finset.sum_mul]
  have hCont {a : Ambient n → ℝ} (ha : ContDiff ℝ 2 a) (i : Fin n) :
      Continuous (fun z ↦ iteratedFDeriv ℝ 2 a z ![b i, b i]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ ![b i,b i]).continuous.comp
      (ha.continuous_iteratedFDeriv le_rfl)
  have hCS (i : Fin n) : HasCompactSupport (fun z ↦ iteratedFDeriv ℝ 2 f z ![b i, b i]) := by
    change HasCompactSupport ((fun A ↦ A ![b i,b i]) ∘ iteratedFDeriv ℝ 2 f)
    exact (hfc.iteratedFDeriv 2).comp_left (by simp)
  have hL (i : Fin n) : Integrable (fun z ↦ f z * iteratedFDeriv ℝ 2 g z ![b i, b i]) :=
    (hf.continuous.mul (hCont hg i)).integrable_of_hasCompactSupport hfc.mul_right
  have hR (i : Fin n) : Integrable (fun z ↦ iteratedFDeriv ℝ 2 f z ![b i, b i] * g z) :=
    ((hCont hf i).mul hg.continuous).integrable_of_hasCompactSupport (hCS i).mul_right
  rw [integral_finsetSum _ (fun i _ ↦ hL i), integral_finsetSum _ (fun i _ ↦ hR i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_hessian_coord hf hg hfc (b i)

/-- The entrance density is the distributional Laplacian of the vertical potential. -/
theorem integral_mul_entranceDensity_last {n : ℕ} {f : Ambient (n + 1) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ z, f z * entranceDensity (z.ofLp (Fin.last n))) =
      ∫ z, (Δ f) z * entrancePotential (z.ofLp (Fin.last n)) := by
  have hg : ContDiff ℝ 2 (fun z : Ambient (n + 1) ↦ entrancePotential (z.ofLp (Fin.last n))) :=
    (entrancePotential_contDiff.of_le (by norm_num)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff
  simpa only [laplacian_entrancePotential_last] using integral_mul_laplacian_eq hf hg hfc

/-- Compactly supported tests annihilate affine vertical functions under the Laplacian pairing. -/
theorem integral_laplacian_mul_affine_last_eq_zero {n : ℕ} {f : Ambient (n + 1) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (a : ℝ) :
    (∫ z, (Δ f) z * (a - z.ofLp (Fin.last n))) = 0 := by
  let g : ℝ → ℝ := fun t ↦ a - t
  have hg : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hg₂ : iteratedDeriv 2 g = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [g, Pi.zero_def]
  have h :=
    integral_mul_laplacian_eq hf
      (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff) hfc
  change (∫ z, f z * (Δ (fun x : Ambient (n + 1) ↦ g (x.ofLp (Fin.last n)))) z) = _ at h
  simp only [laplacian_comp_coordinate (Fin.last n) hg, hg₂, Pi.zero_apply, mul_zero,
    integral_zero] at h
  exact h.symm

end

end Harmonic
