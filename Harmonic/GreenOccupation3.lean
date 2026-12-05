module

public import Harmonic.KilledDynkin
public import Harmonic.DynkinGenerator
public import Harmonic.NestedExit
public import Harmonic.GaussianGenerator
public import Harmonic.PlaneEntrance
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# Green occupation of Brownian motion

The full occupation splits into killed occupation and fresh Brownian
occupation from the first exit position. This split uses the actual
stopped path, with no representation assumption about the killed kernel.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Laplacian NNReal

@[expose] public section

namespace Harmonic

noncomputable section

/-- Nonnegative occupation over the whole future of a path. -/
def pathOccupationAll {n : ℕ} (g : Ambient n → ℝ≥0∞) (w : Path (Ambient n)) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0:ℝ), g (w t.toNNReal)

/-- Nonnegative occupation over the whole future of Brownian motion. -/
def brownianOccupationAll {n : ℕ} (g : Ambient n → ℝ≥0∞) (p : Ambient n) : ℝ≥0∞ :=
  ∫⁻ w, pathOccupationAll g w ∂euclideanWiener n p

private theorem measurable_eval_real {n : ℕ} :
    Measurable (fun z : Path (Ambient n) × ℝ => z.1 z.2.toNNReal) :=
  continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)

theorem measurable_pathOccupationAll {n : ℕ} {g : Ambient n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (pathOccupationAll g) :=
  (hg.comp measurable_eval_real).lintegral_prod_right'

theorem measurable_brownianOccupationAll {n : ℕ} {g : Ambient n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (brownianOccupationAll g) := by
  have h : brownianOccupationAll g = fun p =>
      ∫⁻ w, pathOccupationAll g (translatePath p w) ∂euclideanWiener n (0 : Ambient n) := by
    funext p
    unfold brownianOccupationAll
    have hm : Measurable (translatePath p) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    rw [← map_translatePath_euclideanWiener p, lintegral_map (measurable_pathOccupationAll hg) hm]
  rw [h]
  exact ((measurable_pathOccupationAll hg).comp measurable_translatePath).lintegral_prod_right'

private theorem lintegral_Ici_translate {f : ℝ → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    (∫⁻ t in Ici s, f t) = ∫⁻ t in Ici (0:ℝ), f (s+t) := by
  let T : ℝ → ℝ := (s+·)
  have hT : MeasurePreserving T := measurePreserving_add_left volume s
  have hI : T ⁻¹' Ici s = Ici (0:ℝ) := by
    ext x
    change s ≤ s+x ↔ 0 ≤ x
    constructor <;> intro h <;> linarith
  conv_lhs => rw [← hT.map_eq]
  rw [Measure.restrict_map hT.measurable measurableSet_Ici, hI, lintegral_map hf hT.measurable]

private theorem translate_future_apply {n : ℕ} {D : Set (Ambient n)}
    (w : Path (Ambient n)) (r : Time) :
    translatePath (exitPoint D w) (futurePath (exitTime D w).toNNReal w) r =
      w ((exitTime D w).toNNReal + r) := by
  rw [translatePath_apply, futurePath_apply]
  change w (exitTime D w).toNNReal + (w ((exitTime D w).toNNReal+r) - w (exitTime D w).toNNReal) = _
  abel

private theorem pathOccupationAll_split {n : ℕ} {D : Set (Ambient n)}
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) (w : Path (Ambient n))
    (hFinite : exitTime D w ≠ ⊤) :
    pathOccupationAll g w =
      (∫⁻ t in Ici (0:ℝ), killedPayoff D g t.toNNReal w) +
      pathOccupationAll g
        (translatePath (exitPoint D w) (futurePath (exitTime D w).toNNReal w)) := by
  let s := (exitTime D w).toNNReal
  let f : ℝ → ℝ≥0∞ := fun t => g (w t.toNNReal)
  have hf : Measurable f := hg.comp (w.continuous.measurable.comp measurable_real_toNNReal)
  have hs : 0 ≤ (s:ℝ) := s.coe_nonneg
  have hUnion : Ico (0:ℝ) (s:ℝ) ∪ Ici (s:ℝ) = Ici 0 := by
    ext t
    simp only [mem_union, mem_Ico, mem_Ici]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hs.trans h
    · intro h
      by_cases ht : t < (s:ℝ)
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (le_of_not_gt ht)
  have hDisj : Disjoint (Ico (0:ℝ) (s:ℝ)) (Ici (s:ℝ)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂
  have hBefore :
      (∫⁻ t in Ici (0:ℝ), killedPayoff D g t.toNNReal w) = ∫⁻ t in Ico 0 (s:ℝ), f t := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro t
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem ht]
      have hClock : ((t.toNNReal : Time) : ℝ≥0∞) < exitTime D w ↔ t < (s:ℝ) := by
        rw [← ENNReal.coe_toNNReal hFinite, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal t ht]
      by_cases hts : t < (s:ℝ)
      · rw [indicator_of_mem (show t ∈ Ico 0 (s:ℝ) from ⟨ht, hts⟩),
          killedPayoff, ite_eq_left (hClock.mpr hts)]
      · rw [indicator_of_notMem (fun h : t ∈ Ico 0 (s:ℝ) => hts h.2),
          killedPayoff, ite_eq_right (fun h => hts (hClock.mp h))]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : t ∈ Ico 0 (s:ℝ) => ht h.1)]
  have hAfter : (∫⁻ t in Ici (s:ℝ), f t) =
      pathOccupationAll g (translatePath (exitPoint D w) (futurePath s w)) := by
    rw [lintegral_Ici_translate hf]
    unfold pathOccupationAll
    apply setLIntegral_congr_fun measurableSet_Ici
    intro t ht
    have ht' : 0 ≤ t := ht
    have hs' : 0 ≤ (s:ℝ)+t := add_nonneg hs ht'
    have hTime : Real.toNNReal ((s:ℝ)+t) = s+t.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ hs', Real.coe_toNNReal t ht']
    change g (w (Real.toNNReal ((s:ℝ)+t))) =
      g (translatePath (exitPoint D w) (futurePath s w) t.toNNReal)
    rw [translate_future_apply, hTime]
  change (∫⁻ t in Ici (0:ℝ), f t) = _
  calc
    _ = ∫⁻ t in Ico (0:ℝ) (s:ℝ) ∪ Ici (s:ℝ), f t := by rw [hUnion]
    _ = (∫⁻ t in Ico (0:ℝ) (s:ℝ), f t) + (∫⁻ t in Ici (s:ℝ), f t) :=
      lintegral_union measurableSet_Ici hDisj
    _ = _ := by rw [← hBefore, hAfter]

/-- Full occupation is killed occupation plus full occupation restarted
from the genuine Brownian first exit. -/
theorem brownianOccupationAll_eq_killed_add_exit {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (p : Ambient n)
    (hFinite : ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) :
    brownianOccupationAll g p =
      killedOccupation D g p + ∫⁻ y, brownianOccupationAll g y ∂harmonicMeasure D p := by
  let A : Path (Ambient n) → ℝ≥0∞ := fun w => ∫⁻ t in Ici (0:ℝ), killedPayoff D g t.toNNReal w
  let pair (w : Path (Ambient n)) := (exitPoint D w, futurePath (exitTime D w).toNNReal w)
  let read (v : Ambient n × Path (Ambient n)) := pathOccupationAll g (translatePath v.1 v.2)
  have hA : Measurable A :=
    ((measurable_killedPayoff hD hg).comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).lintegral_prod_right'
  have hPair : Measurable pair := (measurable_exitPoint hD).prodMk
    (measurable_futurePath_stopped (measurable_exitTime hD).ennreal_toNNReal)
  have hRead : Measurable read := (measurable_pathOccupationAll hg).comp measurable_translatePath
  have hAfter : (∫⁻ w, read (pair w) ∂euclideanWiener n p) =
      ∫⁻ y, brownianOccupationAll g y ∂harmonicMeasure D p := by
    rw [← lintegral_map hRead hPair, joint_exit_and_future_of_ae_finite p hD hFinite,
      lintegral_prod _ hRead.aemeasurable]
    apply lintegral_congr
    intro y
    unfold brownianOccupationAll
    have hm : Measurable (translatePath y) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    rw [← map_translatePath_euclideanWiener y, lintegral_map (measurable_pathOccupationAll hg) hm]
  unfold brownianOccupationAll
  calc
    (∫⁻ w, pathOccupationAll g w ∂euclideanWiener n p) =
      ∫⁻ w, A w + read (pair w) ∂euclideanWiener n p :=
        lintegral_congr_ae (hFinite.mono fun w hw => pathOccupationAll_split hg w hw)
    _ = _ := by rw [lintegral_add_left hA, hAfter]; rfl


private theorem density_map_of_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : MeasurePreserving e μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← he.map_eq, Measure.restrict_map he.measurable hs,
    lintegral_map hf he.measurable]
  rfl

private theorem gaussian_pi_density (n : ℕ) (t : Time) (ht : t ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 t) =
      volume.withDensity (fun v : Fin n → ℝ => ∏ i, gaussianPDF 0 t (v i)) := by
  induction n with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
    simp
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hg := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 t) i
    have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm e
    let f : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun z =>
      gaussianPDF 0 t z.1 * ∏ j, gaussianPDF 0 t (z.2 j)
    have hf : Measurable f := by
      exact ((measurable_gaussianPDF _ _).comp measurable_fst).mul
        (Finset.measurable_fun_prod _ fun j _ =>
          (measurable_gaussianPDF _ _).comp ((measurable_pi_apply j).comp measurable_snd))
    have hFactor :
        (fun v : Fin (n + 1) → ℝ => ∏ j, gaussianPDF 0 t (v j)) = f ∘ e := by
      funext v
      rw [i.prod_univ_succAbove]
      rfl
    have hg' := hg.symm e
    rw [hFactor, ← hg'.map_eq, ih, gaussianReal_of_var_ne_zero _ ht,
      prod_withDensity (g := fun v : Fin n → ℝ => ∏ j, gaussianPDF 0 t (v j))
        (measurable_gaussianPDF _ _)
        (Finset.measurable_fun_prod _ fun j _ =>
          (measurable_gaussianPDF _ _).comp (measurable_pi_apply j))]
    have heq : (f ∘ e) ∘ e.symm = f := by
      funext z
      simp
    have h := density_map_of_preserving hv (hf.comp e.measurable)
    rw [heq] at h
    exact h

/-- At positive time, three-dimensional Brownian motion has the Gaussian heat kernel. -/
theorem wiener_eval_withDensity_three (p : Ambient 3) {t : Time} (ht : 0 < t) :
    (euclideanWiener 3 p).map (fun w : Path (Ambient 3) => w t) =
      volume.withDensity (fun x : Ambient 3 =>
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹)^3 *
          Real.exp (-(dist x p)^2 / (2 * (t : ℝ))))) := by
  let read : ScalarPaths 3 → (Fin 3 → ℝ) := fun a i => a i t
  let shift : (Fin 3 → ℝ) → Ambient 3 := fun v => p + WithLp.toLp 2 v
  have hread : Measurable read := .of_eval fun i =>
    (ContinuousMap.measurable_eval (Y := ℝ) t).comp (measurable_pi_apply i)
  have hshift : MeasurePreserving shift volume volume :=
    (measurePreserving_add_left (volume : Measure (Ambient 3)) p).comp
      (PiLp.volume_preserving_toLp (Fin 3))
  have hmu : (coordinateWiener 3).map read = Measure.pi (fun _ : Fin 3 => gaussianReal 0 t) := by
    rw [coordinateWiener_eq_pi]
    have hh := Measure.pi_map_pi (μ := fun _ : Fin 3 => wienerMeasure)
      (f := fun _ : Fin 3 => fun (w : Path ℝ) => w t)
      (fun _ => (ContinuousMap.measurable_eval t).aemeasurable)
    simpa [read, (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq] using hh
  let f : Ambient 3 → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹)^3 *
      Real.exp (-(dist x p)^2 / (2 * (t : ℝ))))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hFactor : (fun v : Fin 3 → ℝ => ∏ i, gaussianPDF 0 t (v i)) = f ∘ shift := by
    funext v
    have hdist : dist (shift v) p ^ 2 = ∑ i, (v i)^2 := by
      rw [dist_eq_norm, show shift v - p = WithLp.toLp 2 v by dsimp [shift]; abel,
        EuclideanSpace.real_norm_sq_eq]
    simp only [Function.comp_apply, f, hdist, gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 t (v i))]
    simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
      ← Finset.sum_neg_distrib]
  rw [euclideanWiener_eq_map, Measure.map_map (ContinuousMap.measurable_eval t)
    (measurable_assemblePaths p)]
  change (coordinateWiener 3).map (shift ∘ read) = volume.withDensity f
  rw [← Measure.map_map hshift.measurable hread, hmu, gaussian_pi_density 3 t ht.ne',
    hFactor, density_map_of_preserving hshift hf]

/-- Radial density of three independent centered coordinates of variance `t`. -/
def heatDensity3 (r t : ℝ) : ℝ :=
  (2 * Real.pi * t) ^ (-(3 / 2) : ℝ) * Real.exp (-(r ^ 2 / (2 * t)))

private def gammaDensity (c u : ℝ) : ℝ :=
  u ^ (-(1 / 2) : ℝ) * Real.exp (-(c * u))

private theorem gammaDensity_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (gammaDensity c) (Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)
  have hg : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hgc : IntegrableOn (fun u ↦ g (c * u)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 hc).2 (by simpa only [mul_zero] using hg)
  apply (integrableOn_congr_fun (g := fun u ↦ (c ^ (1 / 2 : ℝ)) * g (c * u)) ?_
    measurableSet_Ioi).2 (hgc.const_mul _)
  intro u hu
  have hu₀ : 0 < u := hu
  dsimp [gammaDensity, g]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.mul_rpow hc.le hu₀.le, Real.rpow_neg hc.le]
  have hc' := (Real.rpow_pos_of_pos hc (1 / 2 : ℝ)).ne'
  field_simp

private theorem heatDensity3_reciprocal_eq (r : ℝ) {t : ℝ} (ht : 0 < t) :
    heatDensity3 r t = (2 * Real.pi) ^ (-(3 / 2) : ℝ) *
      ((|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • gammaDensity (r ^ 2 / 2) (t ^ (-1 : ℝ))) := by
  rw [heatDensity3, Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) ht.le]
  dsimp [gammaDensity]
  rw [← Real.rpow_mul ht.le, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  have hexp : (-(r ^ 2 / (2 * t))) = -(r ^ 2 / 2 * t⁻¹) := by ring
  rw [hexp]
  rw [mul_assoc, ← mul_assoc (t ^ ((-1 : ℝ) - 1)), ← Real.rpow_add ht]
  congr 3
  norm_num

theorem heatDensity3_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (heatDensity3 r) (Ioi 0) := by
  let c : ℝ := r ^ 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have h := (integrableOn_Ioi_comp_rpow_iff (gammaDensity c) (p := -1) (by norm_num)).2
    (gammaDensity_integrable hc)
  apply (integrableOn_congr_fun (g := fun t ↦ (2 * Real.pi) ^ (-(3 / 2) : ℝ) *
    ((|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • gammaDensity c (t ^ (-1 : ℝ)))) ?_
    measurableSet_Ioi).2 (h.const_mul _)
  exact fun t ht ↦ heatDensity3_reciprocal_eq r ht

theorem integral_heatDensity3 {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi 0, heatDensity3 r t) = 1 / (2 * Real.pi * r) := by
  let c : ℝ := r ^ 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hGamma : (∫ u in Ioi 0, gammaDensity c u) =
      (1 / c) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    simpa only [gammaDensity, show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num,
      Real.Gamma_one_half_eq] using
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hc)
  calc
    _ = (2 * Real.pi) ^ (-(3 / 2) : ℝ) *
      (∫ u in Ioi 0, gammaDensity c u) := by
      rw [← integral_comp_rpow_Ioi (gammaDensity c) (p := -1) (by norm_num),
        ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun t ht ↦ heatDensity3_reciprocal_eq r ht
    _ = 1 / (2 * Real.pi * r) := by
      rw [hGamma]
      have hprod : (2 * Real.pi) ^ (-(3 / 2) : ℝ) =
          ((2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hc' : Real.sqrt (1 / c) = Real.sqrt 2 / r := by
        rw [show 1 / c = 2 / r ^ 2 by dsimp [c]; ring,
          Real.sqrt_div (by norm_num), Real.sqrt_sq hr.le]
      rw [hprod, ← Real.sqrt_eq_rpow, hc', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h₂ : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      field_simp [hr.ne', Real.pi_ne_zero, h₂, hπ]

theorem half_integral_heatDensity3 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * (∫ t in Ioi 0, heatDensity3 r t) = 1 / (4 * Real.pi * r) := by
  rw [integral_heatDensity3 hr]
  ring

theorem lintegral_heatDensity3 {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (heatDensity3 r t)) =
      ENNReal.ofReal (1 / (2 * Real.pi * r)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (heatDensity3_integrable hr),
    integral_heatDensity3 hr]
  filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
    with t ht
  have ht₀ : 0 < t := ht
  unfold heatDensity3
  positivity

theorem half_lintegral_heatDensity3 {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (1 / 2) * (∫⁻ t in Ioi 0, ENNReal.ofReal (heatDensity3 r t)) =
      ENNReal.ofReal (1 / (4 * Real.pi * r)) := by
  rw [lintegral_heatDensity3 hr, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  congr 1
  ring

/-- The Newtonian kernel for minus the three-dimensional Laplacian.
Its value at the pole is the real-valued convention zero, which does
not affect spatial integrals. -/
def newtonKernel3 (p x : Ambient 3) : ℝ :=
  1 / (4 * Real.pi * dist x p)

theorem continuousOn_newtonKernel3 (p : Ambient 3) :
    ContinuousOn (newtonKernel3 p) {p}ᶜ := by
  unfold newtonKernel3
  apply continuousOn_const.div ((continuous_const.mul (continuous_id.dist continuous_const)).continuousOn)
  intro x hx
  exact mul_ne_zero (by positivity : (4:ℝ)*Real.pi ≠ 0) (dist_ne_zero.mpr hx)

theorem measurable_newtonKernel3 :
    Measurable (fun px : Ambient 3 × Ambient 3 => newtonKernel3 px.1 px.2) := by
  unfold newtonKernel3
  fun_prop

theorem newtonKernel3_nonneg (p x : Ambient 3) : 0 ≤ newtonKernel3 p x := by
  unfold newtonKernel3
  positivity

private theorem measurable_heatDensity3 (p : Ambient 3) :
    Measurable (fun tx : ℝ × Ambient 3 => ENNReal.ofReal (heatDensity3 (dist tx.2 p) tx.1)) := by
  unfold heatDensity3
  fun_prop

private theorem wiener_eval_withHeatDensity3 (p : Ambient 3) {t : Time} (ht : 0 < t) :
    (euclideanWiener 3 p).map (fun w : Path (Ambient 3) => w t) =
      volume.withDensity (fun x => ENNReal.ofReal (heatDensity3 (dist x p) (t:ℝ))) := by
  rw [wiener_eval_withDensity_three p ht]
  congr 1
  funext x
  unfold heatDensity3
  congr 2
  have h : 0 ≤ (2 * Real.pi * (t:ℝ)) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h]
  norm_num [neg_div]
  rw [neg_div]

set_option maxHeartbeats 1000000 in
/-- Half of full Brownian occupation is the integral of the Newtonian
kernel against the test. The factor one half matches the Brownian
generator `Δ/2`. -/
theorem half_brownianOccupationAll_eq_newton3 (p : Ambient 3)
    {g : Ambient 3 → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (1/2) * brownianOccupationAll g p =
      ∫⁻ x, ENNReal.ofReal (newtonKernel3 p x) * g x := by
  let K : ℝ → Ambient 3 → ℝ≥0∞ := fun t x => ENNReal.ofReal (heatDensity3 (dist x p) t)
  have hK : Measurable (fun tx : ℝ × Ambient 3 => K tx.1 tx.2) := measurable_heatDensity3 p
  have hEval : Measurable (fun wt : Path (Ambient 3) × ℝ => g (wt.1 wt.2.toNNReal)) :=
    hg.comp measurable_eval_real
  have hTime : brownianOccupationAll g p =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, K t x * g x := by
    unfold brownianOccupationAll pathOccupationAll
    rw [lintegral_lintegral_swap hEval.aemeasurable, ← restrict_Ioi_eq_restrict_Ici]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have htR : 0 < t := ht
    have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr htR
    change (∫⁻ w : Path (Ambient 3), g (w t.toNNReal) ∂euclideanWiener 3 p) =
      ∫⁻ x, K t x * g x
    have hKt : Measurable (K t) := by
      dsimp only [K, heatDensity3]
      fun_prop
    have hLaw : (euclideanWiener 3 p).map (fun w : Path (Ambient 3) => w t.toNNReal) =
        volume.withDensity (K t) := by
      have h := wiener_eval_withHeatDensity3 p htNN
      change _ = volume.withDensity (K (t.toNNReal:ℝ)) at h
      rwa [Real.coe_toNNReal t htR.le] at h
    rw [← lintegral_map hg (ContinuousMap.measurable_eval t.toNNReal), hLaw]
    exact lintegral_withDensity_eq_lintegral_mul (volume : Measure (Ambient 3)) hKt hg
  have hSwap : (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, K t x * g x) =
      ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), K t x) * g x := by
    rw [lintegral_lintegral_swap (hK.mul (hg.comp measurable_snd)).aemeasurable]
    apply lintegral_congr fun x => lintegral_mul_const (g x)
      (hK.comp (measurable_id.prodMk measurable_const))
  have hInt : Measurable (fun x : Ambient 3 => (∫⁻ t in Ioi (0:ℝ), K t x) * g x) :=
    ((hK.comp measurable_swap).lintegral_prod_right').mul hg
  rw [hTime, hSwap, ← lintegral_const_mul _ hInt]
  apply lintegral_congr_ae
  have hoff : ∀ᵐ x ∂(volume : Measure (Ambient 3)), x ≠ p :=
    ae_iff.mpr (by simp)
  filter_upwards [hoff] with x hx
  rw [← mul_assoc, half_lintegral_heatDensity3 (dist_pos.mpr hx)]
  rfl

theorem integrableOn_newtonKernel3_ball (p : Ambient 3) (r : ℝ) :
    IntegrableOn (newtonKernel3 p) (Metric.ball p r) := by
  have hOrigin : IntegrableOn (newtonKernel3 (0 : Ambient 3)) (Metric.ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp [Ambient]) (α := 1) (C := (4*Real.pi)⁻¹)
        (by simp [Ambient])
    · exact ae_of_all _ fun x => by
        unfold newtonKernel3
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_zero_right, Real.rpow_neg_one,
          one_div, mul_inv_rev, mul_comm]
    · exact (measurable_newtonKernel3.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  let T : Ambient 3 → Ambient 3 := fun x => p + x
  have hT : MeasurePreserving T := measurePreserving_add_left volume p
  have hE : MeasurableEmbedding T := (Homeomorph.addLeft p).measurableEmbedding
  have hB : T ⁻¹' Metric.ball p r = Metric.ball 0 r := by
    ext x
    change dist (p+x) p < r ↔ dist x 0 < r
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
  apply (hT.integrableOn_comp_preimage hE).1
  rw [hB]
  exact hOrigin.congr_fun (fun x _ => by
    unfold newtonKernel3
    change 1 / (4 * Real.pi * dist x 0) = 1 / (4 * Real.pi * dist (p+x) p)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]) Metric.isOpen_ball.measurableSet

/-- The Newtonian potential of the Brownian exit distribution. -/
def exitNewtonKernel3 (D : Set (Ambient 3)) (p x : Ambient 3) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (newtonKernel3 y x) ∂harmonicMeasure D p

/-- The Green potential in the normalization of minus the Laplacian. -/
def brownianGreen3 (D : Set (Ambient 3)) (p x : Ambient 3) : ℝ :=
  newtonKernel3 p x - (exitNewtonKernel3 D p x).toReal

theorem measurable_exitNewtonKernel3 {D : Set (Ambient 3)} (hD : IsOpen D) (p : Ambient 3)
    (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    Measurable (exitNewtonKernel3 D p) := by
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ hFinite
  exact (measurable_newtonKernel3.comp measurable_swap).ennreal_ofReal.lintegral_prod_right'

theorem half_killed_add_exit_eq_newtonKernel3 {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {g : Ambient 3 → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (1/2) * killedOccupation D g p +
      (∫⁻ x, exitNewtonKernel3 D p x * g x) =
      ∫⁻ x, ENNReal.ofReal (newtonKernel3 p x)*g x := by
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ hFinite
  have h := congrArg (fun u : ℝ≥0∞ => ENNReal.ofReal (1/2)*u)
    (brownianOccupationAll_eq_killed_add_exit hD p hFinite hg)
  change ENNReal.ofReal (1/2)*brownianOccupationAll g p =
    ENNReal.ofReal (1/2)*(killedOccupation D g p +
      ∫⁻ y, brownianOccupationAll g y ∂harmonicMeasure D p) at h
  rw [half_brownianOccupationAll_eq_newton3 p hg, mul_add, ← lintegral_const_mul _
      (measurable_brownianOccupationAll hg)] at h
  simp_rw [half_brownianOccupationAll_eq_newton3 _ hg] at h
  have hSwap : (∫⁻ y, ∫⁻ x, ENNReal.ofReal (newtonKernel3 y x)*g x ∂volume
      ∂harmonicMeasure D p) = ∫⁻ x, exitNewtonKernel3 D p x * g x := by
    rw [lintegral_lintegral_swap (measurable_newtonKernel3.ennreal_ofReal.mul
      (hg.comp measurable_snd)).aemeasurable]
    apply lintegral_congr
    intro x
    have hy : Measurable (fun y => ENNReal.ofReal (newtonKernel3 y x)) := by
      unfold newtonKernel3
      fun_prop
    unfold exitNewtonKernel3
    exact lintegral_mul_const (μ := harmonicMeasure D p) (g x) hy
  change (∫⁻ x, ENNReal.ofReal (newtonKernel3 p x) * g x ∂volume) =
    ENNReal.ofReal (1/2)*killedOccupation D g p +
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (newtonKernel3 y x)*g x ∂volume ∂harmonicMeasure D p) at h
  exact hSwap ▸ h.symm

theorem ae_exitNewtonKernel3_le_newtonKernel3 {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    exitNewtonKernel3 D p ≤ᵐ[volume] fun x => ENNReal.ofReal (newtonKernel3 p x) := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_exitNewtonKernel3 hD p hFinite)
  intro S hS _
  let g : Ambient 3 → ℝ≥0∞ := S.indicator (fun _ => 1)
  have h := half_killed_add_exit_eq_newtonKernel3 hD p hFinite (measurable_const.indicator hS : Measurable g)
  have hre (f : Ambient 3 → ℝ≥0∞) : (fun x => f x*g x) = S.indicator f := by
    funext x
    by_cases hx : x ∈ S <;> simp [g, hx]
  rw [hre, hre, lintegral_indicator hS, lintegral_indicator hS] at h
  exact (le_add_of_nonneg_left bot_le).trans_eq h

theorem measurable_brownianGreen3 {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    Measurable (brownianGreen3 D p) :=
  (measurable_newtonKernel3.comp (measurable_const.prodMk measurable_id)).sub
    (measurable_exitNewtonKernel3 hD p hFinite).ennreal_toReal

theorem ae_brownianGreen3_nonneg {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    0 ≤ᵐ[volume] brownianGreen3 D p := by
  filter_upwards [ae_exitNewtonKernel3_le_newtonKernel3 hD p hFinite] with x hx
  change 0 ≤ newtonKernel3 p x - (exitNewtonKernel3 D p x).toReal
  rw [sub_nonneg, ← ENNReal.toReal_ofReal (newtonKernel3_nonneg p x)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx

/-- The pointwise Newtonian difference is a density of half the
genuine killed occupation on every test with finite Newtonian integral. -/
theorem half_killedOccupation_eq_integral_brownianGreen3 {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {g : Ambient 3 → ℝ≥0∞} (hg : Measurable g)
    (hInt : (∫⁻ x, ENNReal.ofReal (newtonKernel3 p x)*g x) < ∞) :
    ENNReal.ofReal (1/2)*killedOccupation D g p =
      ∫⁻ x, ENNReal.ofReal (brownianGreen3 D p x)*g x := by
  have hDom := ae_exitNewtonKernel3_le_newtonKernel3 hD p hFinite
  have hAdd : ∀ᵐ x ∂(volume : Measure (Ambient 3)),
      ENNReal.ofReal (brownianGreen3 D p x) + exitNewtonKernel3 D p x =
        ENNReal.ofReal (newtonKernel3 p x) := by
    filter_upwards [hDom] with x hx
    have hxFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    unfold brownianGreen3
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxFin,
      tsub_add_cancel_of_le hx]
  have h := half_killed_add_exit_eq_newtonKernel3 hD p hFinite hg
  have hExitInt : (∫⁻ x, exitNewtonKernel3 D p x*g x) ≠ ∞ := by
    have hProd : (fun x => exitNewtonKernel3 D p x*g x) ≤ᵐ[volume]
        (fun x => ENNReal.ofReal (newtonKernel3 p x)*g x) :=
      hDom.mono fun x hx => mul_le_mul_left hx (g x)
    exact ((lintegral_mono_ae hProd).trans_lt hInt).ne
  apply (ENNReal.add_left_inj hExitInt).mp
  rw [h]
  have hm : Measurable (fun x => ENNReal.ofReal (brownianGreen3 D p x)*g x) :=
    (measurable_brownianGreen3 hD p hFinite).ennreal_ofReal.mul hg
  rw [← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [hAdd] with x hx
  rw [← add_mul, hx]

private theorem integrable_newtonKernel3_mul_compact (p : Ambient 3)
    {f : Ambient 3 → ℝ} (hf : Continuous f) (hSupport : HasCompactSupport f) :
    Integrable (fun x => newtonKernel3 p x * f x) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball p).mp hSupport.isBounded
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hSupport
  have hOn : IntegrableOn (fun x => newtonKernel3 p x*f x) (Metric.ball p r) :=
    (integrableOn_newtonKernel3_ball p r).mul_bdd hf.measurable.aestronglyMeasurable
      (ae_of_all _ hB)
  apply hOn.integrable_of_forall_notMem_eq_zero
  intro x hx
  have hZero : f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (hr h))
  rw [hZero, mul_zero]

private theorem half_brownianGreen3_pairing {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {f : Ambient 3 → ℝ} (hf : Continuous f) (hSupport : HasCompactSupport f) :
    killedOccupation D (fun x => ENNReal.ofReal |f x|) p ≠ ∞ ∧
    Integrable (fun x => brownianGreen3 D p x*f x) ∧
    (1/2:ℝ)*((killedOccupation D (fun x => ENNReal.ofReal (f x)) p).toReal -
      (killedOccupation D (fun x => ENNReal.ofReal (-f x)) p).toReal) =
        ∫ x, brownianGreen3 D p x*f x := by
  let G := brownianGreen3 D p
  let N := newtonKernel3 p
  have hG : Measurable G := measurable_brownianGreen3 hD p hFinite
  have hG0 : 0 ≤ᵐ[volume] G := ae_brownianGreen3_nonneg hD p hFinite
  have hGN : ∀ x, G x ≤ N x := fun x => sub_le_self _ ENNReal.toReal_nonneg
  have hfAbsSupport : HasCompactSupport (fun x => |f x|) :=
    hSupport.comp_left (g := abs) (by simp)
  have hAbs : Integrable (fun x => N x * |f x|) :=
    integrable_newtonKernel3_mul_compact p hf.abs hfAbsSupport
  have hNInt : (∫⁻ x, ENNReal.ofReal (N x)*ENNReal.ofReal |f x|) < ∞ := by
    have hMul : (fun x => ENNReal.ofReal (N x)*ENNReal.ofReal |f x|) =
      fun x => ENNReal.ofReal (N x * |f x|) := funext fun x =>
        (ENNReal.ofReal_mul (newtonKernel3_nonneg p x)).symm
    rw [hMul]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
      mul_nonneg (newtonKernel3_nonneg p x) (abs_nonneg _))).mp hAbs.hasFiniteIntegral
  have hKilled : killedOccupation D (fun x => ENNReal.ofReal |f x|) p ≠ ∞ := by
    have h := half_killed_add_exit_eq_newtonKernel3 hD p hFinite hf.abs.measurable.ennreal_ofReal
    intro he
    rw [he, ENNReal.mul_top
      (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0:ℝ)<1/2)), top_add] at h
    exact hNInt.ne h.symm
  have hPart (q : Ambient 3 → ℝ) (hq : Measurable q) (hBound : ∀ x, q x ≤ |f x|) :
      Integrable (fun x => G x * max (q x) 0) ∧
      (1/2:ℝ)*(killedOccupation D (fun x => ENNReal.ofReal (q x)) p).toReal =
        ∫ x, G x * max (q x) 0 := by
    have hInt : (∫⁻ x, ENNReal.ofReal (N x)*ENNReal.ofReal (q x)) < ∞ :=
      (lintegral_mono fun x => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hBound x)) _).trans_lt hNInt
    have hEq := half_killedOccupation_eq_integral_brownianGreen3 hD p hFinite hq.ennreal_ofReal hInt
    have hEqR := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at hEqR
    have hDom : Integrable (fun x => G x*max (q x) 0) := by
      apply hAbs.mono' ((hG.mul (hq.max measurable_const)).aestronglyMeasurable)
      filter_upwards [hG0] with x hx
      change 0 ≤ G x at hx
      change ‖G x*max (q x) 0‖ ≤ N x*|f x|
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (le_max_right _ _))]
      exact mul_le_mul (hGN x) (max_le (hBound x) (abs_nonneg _))
        (le_max_right _ _) (newtonKernel3_nonneg p x)
    refine ⟨hDom, hEqR.trans ?_⟩
    have hm : Measurable (fun x => ENNReal.ofReal (G x)*ENNReal.ofReal (q x)) :=
      hG.ennreal_ofReal.mul hq.ennreal_ofReal
    change (∫⁻ x, ENNReal.ofReal (G x)*ENNReal.ofReal (q x)).toReal = _
    rw [← integral_toReal hm.aemeasurable
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hG0] with x hx
    exact by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal']
  obtain ⟨hPos, hPosEq⟩ := hPart f hf.measurable (fun _ => le_abs_self _)
  obtain ⟨hNeg, hNegEq⟩ := hPart (fun x => -f x) hf.measurable.neg
    (fun x => (neg_le_neg (neg_abs_le (f x))).trans_eq (neg_neg _))
  have hSplit (x : Ambient 3) : G x * max (f x) 0 - G x * max (-f x) 0 = G x*f x := by
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_sub, mul_neg, neg_neg]
  refine ⟨hKilled, (hPos.sub hNeg).congr (ae_of_all _ hSplit), ?_⟩
  rw [mul_sub, hPosEq, hNegEq, ← integral_sub hPos hNeg]
  exact integral_congr_ae (ae_of_all _ hSplit)

/-- Distributional Laplacian of the actual Brownian Green function.
The outward exit measure has positive sign and the unit pole has
negative sign. -/
theorem brownianGreen3_distributional_laplacian {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {φ : Ambient 3 → ℝ} (hφ : ContDiff ℝ 3 φ) (hSupport : HasCompactSupport φ) :
    Integrable (fun x => brownianGreen3 D p x*(Δ φ) x) ∧
    (∫ x, brownianGreen3 D p x*(Δ φ) x) = (∫ y, φ y ∂harmonicMeasure D p) - φ p := by
  let f : Ambient 3 → ℝ := fun x => (Δ φ) x / 2
  have hf : Continuous f := (continuous_laplacian_of_contDiff (hφ.of_le (by norm_num))).div_const _
  have hfSupport : HasCompactSupport f :=
    (hasCompactSupport_laplacian hSupport).comp_left (g := fun v : ℝ => v/2) (by simp)
  obtain ⟨hAbs, hInt, hRep⟩ := half_brownianGreen3_pairing hD p hFinite hf hfSupport
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hSupport
  have hCap : ∀ᵐ w ∂euclideanWiener 3 p, ∀ T : Time,
      |φ (w (boundedExitTime D T w))| ≤ B :=
    ae_of_all _ fun w T => by simpa only [Real.norm_eq_abs] using hB (w (boundedExitTime D T w))
  have hDy := dynkin_exit_of_boundedExit p hD hφ.continuous.measurable hf.measurable
    hFinite hCap (fun T => dynkin_boundedExit_laplacian_compactSupport p hD T hφ hSupport) hAbs
  have hDouble (x : Ambient 3) : 2*(brownianGreen3 D p x*f x) = brownianGreen3 D p x*(Δ φ) x := by
    dsimp [f]
    ring
  refine ⟨(hInt.const_mul 2).congr (ae_of_all _ hDouble), ?_⟩
  calc
    _ = ∫ x, 2*(brownianGreen3 D p x*f x) :=
      integral_congr_ae (ae_of_all _ fun x => (hDouble x).symm)
    _ = _ := by rw [integral_const_mul, ← hRep, hDy]; ring

/-- At an observation point away from the frontier, the Green potential
is the pointwise Newtonian kernel minus its actual Brownian exit average. -/
theorem brownianGreen3_pointwise_formula_off_frontier {D : Set (Ambient 3)} (hD : IsOpen D)
    {p x : Ambient 3} (hp : p ∈ D) (hx : x ∉ frontier D)
    (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    Integrable (fun y => newtonKernel3 y x) (harmonicMeasure D p) ∧
    brownianGreen3 D p x = newtonKernel3 p x -
      ∫ y, newtonKernel3 y x ∂harmonicMeasure D p := by
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ hFinite
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  have hFront : ∀ᵐ y ∂harmonicMeasure D p, y ∈ frontier D :=
    ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)
  have hCap : ∀ᵐ y ∂harmonicMeasure D p, newtonKernel3 y x ≤ 1 / (4*Real.pi*r) := by
    filter_upwards [hFront] with y hy
    have hDist : r ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_gt (fun h => hBall h hy)
    unfold newtonKernel3
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hDist (by positivity)
  have hm : Measurable (fun y => newtonKernel3 y x) := by
    unfold newtonKernel3
    fun_prop
  have hInt : Integrable (fun y => newtonKernel3 y x) (harmonicMeasure D p) := by
    apply (integrable_const (μ := harmonicMeasure D p) (1 / (4*Real.pi*r))).mono' hm.aestronglyMeasurable
    filter_upwards [hCap] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (newtonKernel3_nonneg y x)]
    exact hy
  refine ⟨hInt, ?_⟩
  have hReal : (exitNewtonKernel3 D p x).toReal = ∫ y, newtonKernel3 y x ∂harmonicMeasure D p := by
    unfold exitNewtonKernel3
    rw [← integral_toReal (μ := harmonicMeasure D p) hm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => ENNReal.toReal_ofReal (newtonKernel3_nonneg y x))
  rw [brownianGreen3, hReal]

theorem brownianGreen3_pointwise_formula {D : Set (Ambient 3)} (hD : IsOpen D)
    {p x : Ambient 3} (hp : p ∈ D) (hx : x ∈ D)
    (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    Integrable (fun y => newtonKernel3 y x) (harmonicMeasure D p) ∧
    brownianGreen3 D p x = newtonKernel3 p x -
      ∫ y, newtonKernel3 y x ∂harmonicMeasure D p :=
  brownianGreen3_pointwise_formula_off_frontier hD hp
    (fun h => h.2 (by rwa [hD.interior_eq])) hFinite

/-- The spatial Green density is zero almost everywhere off the fluid.
This follows directly from killed occupation, without assuming a
pointwise boundary trace. -/
theorem ae_brownianGreen3_eq_zero_on_compl {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    brownianGreen3 D p =ᵐ[(volume : Measure (Ambient 3)).restrict Dᶜ] 0 := by
  let f : Ambient 3 → ℝ≥0∞ := fun x => ENNReal.ofReal (newtonKernel3 p x)
  have hf : Measurable f := by
    unfold f newtonKernel3
    fun_prop
  have hEq : exitNewtonKernel3 D p =ᵐ[(volume : Measure (Ambient 3)).restrict Dᶜ] f := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_exitNewtonKernel3 hD p hFinite) hf
    intro S hS _
    rw [Measure.restrict_restrict hS]
    let g : Ambient 3 → ℝ≥0∞ := (S ∩ Dᶜ).indicator (fun _ => 1)
    have hsD : MeasurableSet (S ∩ Dᶜ) := hS.inter hD.measurableSet.compl
    have hg : Measurable g := measurable_const.indicator hsD
    have hKill : killedOccupation D g p = 0 := by
      have hPayoff (w : Path (Ambient 3)) (t : ℝ) : killedPayoff D g t.toNNReal w = 0 := by
        unfold killedPayoff
        split_ifs with h
        · have hx := (lt_exitTime_iff_forall hD w t.toNNReal).mp h _ le_rfl
          unfold g
          exact indicator_of_notMem (s := S ∩ Dᶜ) (a := w t.toNNReal) (fun hz => hz.2 hx) _
        · rfl
      simp [killedOccupation, hPayoff]
    have h := half_killed_add_exit_eq_newtonKernel3 hD p hFinite hg
    have hre (v : Ambient 3 → ℝ≥0∞) : (fun x => v x*g x) = (S ∩ Dᶜ).indicator v := by
      funext x
      by_cases hx : x ∈ S ∩ Dᶜ <;> simp [g, hx]
    rw [hKill, mul_zero, zero_add, hre, hre, lintegral_indicator hsD, lintegral_indicator hsD] at h
    exact h
  filter_upwards [hEq] with x hx
  change newtonKernel3 p x - (exitNewtonKernel3 D p x).toReal = 0
  rw [hx, ENNReal.toReal_ofReal (newtonKernel3_nonneg p x), sub_self]

/-- Away from the exit frontier, the actual exit-average potential is
continuous in the observation point by local domination. -/
theorem continuousOn_exitNewtonKernel3_toReal {D : Set (Ambient 3)} (hD : IsOpen D)
    {p : Ambient 3} (hp : p ∈ D)
    (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    ContinuousOn (fun x => (exitNewtonKernel3 D p x).toReal) (frontier D)ᶜ := by
  let μ := harmonicMeasure D p
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ hFinite
  have hFront : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)
  have hEq (x) (hx : x ∈ (frontier D)ᶜ) :
      (exitNewtonKernel3 D p x).toReal = ∫ y, newtonKernel3 y x ∂μ := by
    have h := (brownianGreen3_pointwise_formula_off_frontier hD hp hx hFinite).2
    exact sub_right_inj.mp h
  apply ContinuousOn.congr ?_ hEq
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / (4*Real.pi*(r/2)))
  · exact Eventually.of_forall fun z => by
      have hm : Measurable (fun y => newtonKernel3 y z) := by
        unfold newtonKernel3
        fun_prop
      exact hm.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < r/2 by positivity)] with z hz
    filter_upwards [hFront] with y hy
    have hDist : r/2 ≤ dist z y := by
      have hxy : r ≤ dist y x := le_of_not_gt fun h => hBall h hy
      have ht := dist_triangle y z x
      rw [dist_comm y z] at ht
      have hzx : dist z x < r/2 := hz
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (newtonKernel3_nonneg y z)]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hDist (by positivity)
  · exact integrable_const _
  · filter_upwards [hFront] with y hy
    exact (continuousOn_newtonKernel3 y x (fun he : x = y => hx (he ▸ hy))).continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (fun he : x = y => hx (he ▸ hy)))

/-- An exterior observation outside the closure sees the same Newtonian
potential from the starting pole and from the actual Brownian exit law. -/
theorem integral_exit_newtonKernel3_of_notMem_closure {D : Set (Ambient 3)}
    (hD : IsOpen D) {p x : Ambient 3} (hp : p ∈ D) (hx : x ∉ closure D)
    (hFinite : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤) :
    Integrable (fun y => newtonKernel3 y x) (harmonicMeasure D p) ∧
    (∫ y, newtonKernel3 y x ∂harmonicMeasure D p) = newtonKernel3 p x := by
  have hFr : (closure D)ᶜ ⊆ (frontier D)ᶜ := compl_subset_compl.mpr frontier_subset_closure
  have hCont : ContinuousOn (brownianGreen3 D p) (closure D)ᶜ :=
    ((continuousOn_newtonKernel3 p).mono
    (show (closure D)ᶜ ⊆ {p}ᶜ from fun z hz (he : z = p) => hz (he ▸ subset_closure hp))).sub
      ((continuousOn_exitNewtonKernel3_toReal hD hp hFinite).mono hFr)
  have hAE := ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr subset_closure)
    (ae_brownianGreen3_eq_zero_on_compl hD p hFinite)
  have hZero := Measure.eqOn_open_of_ae_eq hAE isClosed_closure.isOpen_compl hCont continuousOn_const hx
  obtain ⟨hInt, hFormula⟩ := brownianGreen3_pointwise_formula_off_frontier hD hp (hFr hx) hFinite
  exact ⟨hInt, (sub_eq_zero.mp (hFormula.symm.trans hZero)).symm⟩

theorem integrableOn_newtonKernel3_of_measure_lt_top (p : Ambient 3)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) (hFin : volume S < ∞) :
    IntegrableOn (newtonKernel3 p) S := by
  have hNear : IntegrableOn (newtonKernel3 p) (S ∩ Metric.ball p 1) :=
    (integrableOn_newtonKernel3_ball p 1).mono_set inter_subset_right
  have hMeas : MeasurableSet (S \ Metric.ball p 1) := hS.diff Metric.isOpen_ball.measurableSet
  have hFarFin : volume (S \ Metric.ball p 1) ≠ ∞ :=
    ne_top_of_le_ne_top hFin.ne (measure_mono sdiff_subset)
  have hFar : IntegrableOn (newtonKernel3 p) (S \ Metric.ball p 1) := by
    have hm : Measurable (newtonKernel3 p) := by
      unfold newtonKernel3
      fun_prop
    apply (integrableOn_const (C := 1/(4*Real.pi)) hFarFin).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hMeas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (newtonKernel3_nonneg p x)]
    have hDist : 1 ≤ dist x p := le_of_not_gt hx.2
    have hPi : 0 ≤ 4*Real.pi := by positivity
    unfold newtonKernel3
    exact one_div_le_one_div_of_le (by positivity)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hDist hPi)
  rw [← inter_union_sdiff S (Metric.ball p 1)]
  exact hNear.union hFar

/-- Enlarging the fluid can only increase the actual killed lifetime
occupation of a nonnegative test. -/
theorem killedOccupation_mono_domain {n : ℕ} {D U : Set (Ambient n)}
    (hDU : D ⊆ U) (g : Ambient n → ℝ≥0∞) (p : Ambient n) :
    killedOccupation D g p ≤ killedOccupation U g p := by
  unfold killedOccupation
  apply lintegral_mono fun w => lintegral_mono fun t => ?_
  unfold killedPayoff
  by_cases hD : (t.toNNReal:ℝ≥0∞) < exitTime D w
  · rw [ite_eq_left hD, ite_eq_left (hD.trans_le (exitTime_mono_domain hDU w))]
  · rw [ite_eq_right hD]
    exact bot_le

/-- Domain monotonicity of the Green density inherits the actual
Brownian occupation comparison, without a boundary-value principle. -/
theorem ae_brownianGreen3_mono_domain {D U : Set (Ambient 3)}
    (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U) (p : Ambient 3)
    (hFinD : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    (hFinU : ∀ᵐ w ∂euclideanWiener 3 p, exitTime U w ≠ ⊤) :
    brownianGreen3 D p ≤ᵐ[volume] brownianGreen3 U p := by
  let get (V : Set (Ambient 3)) (x : Ambient 3) := ENNReal.ofReal (brownianGreen3 V p x)
  have hAe : get D ≤ᵐ[volume] get U := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (measurable_brownianGreen3 hD p hFinD).ennreal_ofReal
    intro S hS hFin
    let g : Ambient 3 → ℝ≥0∞ := S.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hS
    have hre (v : Ambient 3 → ℝ≥0∞) : (fun x => v x*g x) = S.indicator v := by
      funext x
      by_cases hx : x ∈ S <;> simp [g, hx]
    have hInt : (∫⁻ x, ENNReal.ofReal (newtonKernel3 p x)*g x) < ∞ := by
      rw [hre, lintegral_indicator hS]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (newtonKernel3_nonneg p))).mp
        (integrableOn_newtonKernel3_of_measure_lt_top p hS hFin).hasFiniteIntegral
    have hKD := half_killedOccupation_eq_integral_brownianGreen3 hD p hFinD hg hInt
    have hKU := half_killedOccupation_eq_integral_brownianGreen3 hU p hFinU hg hInt
    rw [hre, lintegral_indicator hS] at hKD hKU
    change (∫⁻ x in S, ENNReal.ofReal (brownianGreen3 D p x)) ≤
      ∫⁻ x in S, ENNReal.ofReal (brownianGreen3 U p x)
    rw [← hKD, ← hKU]
    gcongr
    exact killedOccupation_mono_domain hDU g p
  filter_upwards [hAe, ae_brownianGreen3_nonneg hU p hFinU] with x hx hxU
  exact (ENNReal.ofReal_le_ofReal_iff hxU).mp hx

/-- At interior observations distinct from the pole, occupation monotonicity
upgrades to pointwise Green monotonicity by continuity. -/
theorem brownianGreen3_mono_domain {D U : Set (Ambient 3)}
    (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U) {p x : Ambient 3}
    (hp : p ∈ D) (hx : x ∈ D) (hxp : x ≠ p)
    (hFinD : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    (hFinU : ∀ᵐ w ∂euclideanWiener 3 p, exitTime U w ≠ ⊤) :
    brownianGreen3 D p x ≤ brownianGreen3 U p x := by
  let S := D \ {p}
  have hS : IsOpen S := hD.sdiff isClosed_singleton
  have hCont (V : Set (Ambient 3)) (hV : IsOpen V) (hDV : D ⊆ V)
      (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime V w ≠ ⊤) :
      ContinuousOn (brownianGreen3 V p) S :=
    ((continuousOn_newtonKernel3 p).mono (show S ⊆ {p}ᶜ from sdiff_subset_compl _ _)).sub
      ((continuousOn_exitNewtonKernel3_toReal hV (hDV hp) hFin).mono
        (show S ⊆ (frontier V)ᶜ from fun z (hz : z ∈ S) hF =>
          hF.2 (by rw [hV.interior_eq]; exact hDV hz.1)))
  have hDCont := hCont D hD Subset.rfl hFinD
  have hUCont := hCont U hU hDU hFinU
  have hAE : (fun z => max (brownianGreen3 D p z) (brownianGreen3 U p z)) =ᵐ[volume]
      brownianGreen3 U p :=
    (ae_brownianGreen3_mono_domain hD hU hDU p hFinD hFinU).mono fun _ hz => max_eq_right hz
  have hMaxCont : ContinuousOn (fun z => max (brownianGreen3 D p z) (brownianGreen3 U p z)) S :=
    hDCont.sup hUCont
  have h := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (s := S) hAE) hS
      hMaxCont hUCont (show x ∈ S from ⟨hx, hxp⟩)
  exact (le_max_left _ _).trans_eq h

end

end Harmonic
