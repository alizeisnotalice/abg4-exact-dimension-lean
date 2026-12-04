module

public import Harmonic.EuclideanMarkov
public import Harmonic.HorizontalProjection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Planar Brownian motion and polar points

Stopping at a point transfers the occupation of a nearby box over the next unit interval
to a fresh Brownian path. From a distant start the expected occupation is at most
a constant times the box area. From the center it has an additional logarithmic factor.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

noncomputable section

/-- The event of a hit of the given point no later than the specified time. -/
def hitBy {n : ℕ} (q : Ambient n) (T : Time) : Set (Path (Ambient n)) :=
  {γ | exitTime ({q}ᶜ) γ ≤ (T : ℝ≥0∞)}

/-- Time spent with displacement from `q` in `S` up to positive real time `L`. -/
def centeredOccupation {n : ℕ} (q : Ambient n) (S : Set (Ambient n)) (L : ℝ)
    (γ : Path (Ambient n)) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioc 0 L, S.indicator (fun _ => 1) (γ t.toNNReal - q)

private lemma occupationIntegrand_measurable {n : ℕ} (q : Ambient n)
    {S : Set (Ambient n)} (hS : MeasurableSet S) :
    Measurable (fun p : Path (Ambient n) × ℝ =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 p.2.toNNReal - q)) :=
  (measurable_const.indicator hS).comp
    ((continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))).sub measurable_const)

private lemma measurable_centeredOccupation {n : ℕ} (q : Ambient n)
    {S : Set (Ambient n)} (hS : MeasurableSet S) (L : ℝ) :
    Measurable (centeredOccupation q S L) :=
  (occupationIntegrand_measurable q hS).lintegral_prod_right

private lemma path_hits_at_exitTime {n : ℕ} (q : Ambient n) (γ : Path (Ambient n))
    (hfin : exitTime ({q}ᶜ) γ ≠ ⊤) :
    γ (exitTime ({q}ᶜ) γ).toNNReal = q := by
  let s := (exitTime ({q}ᶜ) γ).toNNReal
  have hopen : IsOpen ({q}ᶜ : Set (Ambient n)) := isClosed_singleton.isOpen_compl
  have hs : (s : ℝ≥0∞) = exitTime ({q}ᶜ) γ := ENNReal.coe_toNNReal hfin
  obtain ⟨u, hu, hout⟩ := (exitTime_le_iff_exists hopen γ s).1 hs.ge
  have hle : exitTime ({q}ᶜ) γ ≤ (u : ℝ≥0∞) :=
    (exitTime_le_iff_exists hopen γ u).2 ⟨u, le_rfl, hout⟩
  have hsu : s ≤ u := by exact_mod_cast (hs ▸ hle)
  simpa [hu.antisymm hsu] using hout

private lemma centeredOccupation_shift_le {n : ℕ} (q : Ambient n)
    (S : Set (Ambient n)) (T u : Time) (hu : u ≤ T)
    (γ : Path (Ambient n)) (hHit : γ u = q) :
    centeredOccupation 0 S 1 (futurePath u γ) ≤ centeredOccupation q S ((T : ℝ) + 1) γ := by
  let F (v : ℝ) := S.indicator (fun _ => (1 : ℝ≥0∞)) (γ v.toNNReal - q)
  have heq : centeredOccupation 0 S 1 (futurePath u γ) =
      ∫⁻ t : ℝ in Ioc 0 1, F ((u : ℝ) + t) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [F, futurePath_apply, sub_zero, hHit,
      Real.toNNReal_add u.coe_nonneg ht.1.le, Real.toNNReal_coe]
  rw [heq, (measurePreserving_add_left (volume : Measure ℝ) (u : ℝ)).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft (u : ℝ)).measurableEmbedding]
  apply lintegral_mono_set
  rintro t ⟨v, hv, rfl⟩
  exact ⟨add_pos_of_nonneg_of_pos u.coe_nonneg hv.1,
    add_le_add (by exact_mod_cast hu) hv.2⟩

/-- The mass of the hit-by-time event times the mean unit occupation from the target centre is
bounded by the mean occupation from the pole up to one unit after the cutoff. -/
theorem hitBy_mul_mean_occupation_le {n : ℕ} (p q : Ambient n) (T : Time)
    {S : Set (Ambient n)} (hS : MeasurableSet S) :
    euclideanWiener n p (hitBy q T) *
      (∫⁻ γ, centeredOccupation 0 S 1 γ ∂euclideanWiener n 0) ≤
      ∫⁻ γ, centeredOccupation q S ((T : ℝ) + 1) γ ∂euclideanWiener n p := by
  let μ := euclideanWiener n p
  let D : Set (Ambient n) := {q}ᶜ
  let τ := exitTime D
  let A := hitBy q T
  let G (γ : Path (Ambient n)) := futurePath (τ γ).toNNReal γ
  have hopen : IsOpen D := isClosed_singleton.isOpen_compl
  have hτ := exitTime_isStoppingTime hopen
  have hA : MeasurableSet[hτ.measurableSpace] A := hτ.measurableSet_le' T
  have hAm := hτ.measurableSpace_le _ hA
  have hfin : ∀ᵐ γ ∂μ.restrict A, τ γ ≠ ⊤ := by
    filter_upwards [ae_restrict_mem (μ := μ) hAm] with γ hγ
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hγ
  have hLaw : (μ.restrict A).map G = μ A • euclideanWiener n 0 :=
    map_restrict_futurePath_aeFiniteStoppingTime
      (fun s _ hs => map_restrict_futurePath_euclideanWiener p s hs) hτ hA hfin
  have hG : Measurable G := measurable_futurePath_stopped
    (ENNReal.measurable_toNNReal.comp (measurable_exitTime hopen))
  have hL : (∫⁻ γ, centeredOccupation 0 S 1 (G γ) ∂μ.restrict A) =
      μ A * ∫⁻ γ, centeredOccupation 0 S 1 γ ∂euclideanWiener n 0 := by
    rw [← lintegral_map (measurable_centeredOccupation 0 hS 1) hG, hLaw, lintegral_smul_measure]
    rfl
  rw [← hL]
  apply le_trans (b := ∫⁻ γ, centeredOccupation q S ((T : ℝ) + 1) γ ∂μ.restrict A)
    (lintegral_mono_ae ?_)
  · exact lintegral_mono' Measure.restrict_le_self le_rfl
  filter_upwards [ae_restrict_mem (μ := μ) hAm, hfin] with γ hγ hf
  have hu : (τ γ).toNNReal ≤ T := by
    have hγ' : τ γ ≤ (T : ℝ≥0∞) := hγ
    rw [← ENNReal.coe_toNNReal hf] at hγ'
    exact ENNReal.coe_le_coe.mp hγ'
  exact centeredOccupation_shift_le q S T _ hu γ (path_hits_at_exitTime q γ hf)

private def centerSquare (r : ℝ) : Set (Ambient 2) :=
  {z | ∀ i, z.ofLp i ∈ Icc (-r) r}

private lemma measurableSet_centerSquare (r : ℝ) : MeasurableSet (centerSquare r) := by
  simp only [centerSquare, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable measurableSet_Icc

private def gaussianSquareMass (a b : ℝ) (t : Time) (r : ℝ) : ℝ≥0∞ :=
  gaussianReal a t (Icc (-r) r) * gaussianReal b t (Icc (-r) r)

private lemma wiener_square_at (p q : Ambient 2) (t : Time) (r : ℝ) :
    euclideanWiener 2 p {γ | γ t - q ∈ centerSquare r} =
      gaussianSquareMass ((p-q).ofLp 0) ((p-q).ofLp 1) t r := by
  let S : Set (Path (Ambient 2)) := {γ | γ t - q ∈ centerSquare r}
  let B (i : Fin 2) : Set (Path ℝ) :=
    {γ | (p-q).ofLp i + γ t ∈ Icc (-r) r}
  have hB (i : Fin 2) : MeasurableSet (B i) :=
    (measurable_const.add (ContinuousMap.measurable_eval t)) measurableSet_Icc
  have hS : MeasurableSet S :=
    ((ContinuousMap.measurable_eval t).sub measurable_const) (measurableSet_centerSquare r)
  have hpre : assemblePaths p ⁻¹' S = Set.univ.pi B := by
    ext paths
    simp only [S, B, centerSquare, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_ofPred_eq]
    have heq (i : Fin 2) :
        (assemblePaths p paths t - q).ofLp i = (p-q).ofLp i + paths i t := by
      change (assemblePaths p paths t).ofLp i - q.ofLp i =
        p.ofLp i - q.ofLp i + paths i t
      rw [assemblePaths_coordinate]
      ring
    simp only [heq]
  change euclideanWiener 2 p S = _
  rw [euclideanWiener_eq_map, Measure.map_apply (measurable_assemblePaths p) hS,
    hpre, coordinateWiener_eq_pi, Measure.pi_pi, Fin.prod_univ_two]
  have he (i : Fin 2) : wienerMeasure (B i) =
      gaussianReal ((p-q).ofLp i) t (Icc (-r) r) := by
    have h := gaussianReal_const_add (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t)
      ((p-q).ofLp i)
    have hm : Measurable (fun γ : Path ℝ => (p-q).ofLp i + γ t) :=
      measurable_const.add (ContinuousMap.measurable_eval t)
    rw [show B i = (fun γ : Path ℝ => (p-q).ofLp i + γ t) ⁻¹' Icc (-r) r from rfl,
      ← Measure.map_apply hm measurableSet_Icc, h.map_eq, zero_add]
  rw [he, he, gaussianSquareMass]

private lemma centeredOccupation_mean_eq {n : ℕ} (p q : Ambient n) {S : Set (Ambient n)}
    (hS : MeasurableSet S) (L : ℝ) :
    (∫⁻ γ, centeredOccupation q S L γ ∂euclideanWiener n p) =
      ∫⁻ t in Ioc (0 : ℝ) L, euclideanWiener n p {γ | γ t.toNNReal - q ∈ S} := by
  unfold centeredOccupation
  rw [lintegral_lintegral_swap (occupationIntegrand_measurable q hS).aemeasurable]
  apply lintegral_congr
  intro t
  let A : Set (Path (Ambient n)) := {γ | γ t.toNNReal - q ∈ S}
  have hA : MeasurableSet A :=
    ((ContinuousMap.measurable_eval _).sub measurable_const) hS
  change (∫⁻ γ, S.indicator (fun _ => 1) (γ t.toNNReal - q) ∂euclideanWiener n p) =
    euclideanWiener n p A
  have heq : (fun γ : Path (Ambient n) => S.indicator (fun _ => (1 : ℝ≥0∞))
      (γ t.toNNReal - q)) = A.indicator 1 := by
    funext γ
    by_cases h : γ t.toNNReal - q ∈ S <;> simp [A, h]
  rw [heq, lintegral_indicator_one hA]

private lemma gaussianSquareMass_eq_integral (a b : ℝ) {t : Time} (ht : 0 < t) (r : ℝ) :
    gaussianSquareMass a b t r =
      ∫⁻ x in Icc (-r) r, ∫⁻ y in Icc (-r) r,
        ENNReal.ofReal (Real.exp (-((x-a)^2 + (y-b)^2) / (2*(t : ℝ))) / (2*Real.pi*(t : ℝ))) := by
  refine (show gaussianSquareMass a b t r =
    ∫⁻ x in Icc (-r) r, ∫⁻ y in Icc (-r) r, gaussianPDF a t x * gaussianPDF b t y from ?_).trans ?_
  · rw [gaussianSquareMass, gaussianReal_apply _ ht.ne', gaussianReal_apply _ ht.ne']
    simp_rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_mul_const _ (measurable_gaussianPDF _ _)]
  · apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal_def]
    rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_two, inv_pow,
      Real.sq_sqrt (by positivity), div_eq_mul_inv (Real.exp _), mul_comm]
    congr 2
    ring

private lemma setLIntegral_square_const {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (∫⁻ _x in Icc (-r) r, ∫⁻ _y in Icc (-r) r, ENNReal.ofReal c) =
      ENNReal.ofReal ((2*r)^2*c) := by
  rw [setLIntegral_const, setLIntegral_const, Real.volume_Icc]
  have heq : r - -r = 2*r := by ring
  rw [heq]
  have hr2 : 0 ≤ 2*r := by positivity
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc hr2)]
  congr 1
  ring

private lemma gaussianSquareMass_le {a b r c : ℝ} {t : Time} (ht : 0 < t) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r,
      Real.exp (-((x-a)^2+(y-b)^2)/(2*(t : ℝ))) / (2*Real.pi*(t : ℝ)) ≤ c) :
    gaussianSquareMass a b t r ≤ ENNReal.ofReal ((2*r)^2*c) := by
  rw [gaussianSquareMass_eq_integral a b ht, ← setLIntegral_square_const hr hc]
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  apply setLIntegral_mono' measurableSet_Icc
  intro y hy
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma le_gaussianSquareMass {a b r c : ℝ} {t : Time} (ht : 0 < t) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r,
      c ≤ Real.exp (-((x-a)^2+(y-b)^2)/(2*(t : ℝ))) / (2*Real.pi*(t : ℝ))) :
    ENNReal.ofReal ((2*r)^2*c) ≤ gaussianSquareMass a b t r := by
  rw [gaussianSquareMass_eq_integral a b ht, ← setLIntegral_square_const hr hc]
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  apply setLIntegral_mono' measurableSet_Icc
  intro y hy
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private def centerDensityConstant : ℝ :=
  Real.exp (-1) / (2 * Real.pi)

private lemma centerDensityConstant_pos : 0 < centerDensityConstant := by
  unfold centerDensityConstant
  positivity

private lemma planarDensity_le_away {a b x y D t : ℝ}
    (ht : 0 < t) (hD : 0 < D) (hsep : D ≤ |x-a| ∨ D ≤ |y-b|) :
    Real.exp (-((x-a)^2+(y-b)^2)/(2*t)) / (2*Real.pi*t) ≤ 1 / (Real.pi*D^2) := by
  have hsq : D^2 ≤ (x-a)^2+(y-b)^2 := by
    rcases hsep with h | h
    · have hh : D^2 ≤ |x-a|^2 := pow_le_pow_left₀ hD.le h 2
      rw [sq_abs] at hh
      linarith [sq_nonneg (y-b)]
    · have hh : D^2 ≤ |y-b|^2 := pow_le_pow_left₀ hD.le h 2
      rw [sq_abs] at hh
      linarith [sq_nonneg (x-a)]
  let u := D^2 / (2*t)
  have hu : 0 < u := by dsimp [u]; positivity
  have hupper : Real.exp (-((x-a)^2+(y-b)^2)/(2*t)) ≤ u⁻¹ := by
    calc
      _ ≤ Real.exp (-u) := by
        apply Real.exp_le_exp.mpr
        unfold u
        rw [neg_div, neg_le_neg_iff]
        gcongr
      _ = (Real.exp u)⁻¹ := Real.exp_neg u
      _ ≤ u⁻¹ := inv_anti₀ hu (by linarith [Real.add_one_le_exp u])
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi*t)).2
  refine hupper.trans_eq ?_
  dsimp [u]
  field_simp

private lemma gaussianSquareMass_le_away {a b r D : ℝ} {t : Time}
    (ht : 0 < t) (hr : 0 ≤ r) (hD : 0 < D) (hsep : r+D ≤ |a| ∨ r+D ≤ |b|) :
    gaussianSquareMass a b t r ≤ ENNReal.ofReal ((2*r)^2*(1/(Real.pi*D^2))) := by
  apply gaussianSquareMass_le ht hr (by positivity)
  intro x hx y hy
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  apply planarDensity_le_away ht' hD
  rcases hsep with ha | hb
  · left
    have hx' : |x| ≤ r := abs_le.2 hx
    have h := abs_sub_abs_le_abs_sub a x
    rw [abs_sub_comm a x] at h
    linarith
  · right
    have hy' : |y| ≤ r := abs_le.2 hy
    have h := abs_sub_abs_le_abs_sub b y
    rw [abs_sub_comm b y] at h
    linarith

private lemma gaussianSquareMass_center_lower {r : ℝ} {t : Time} (ht : 0 < t)
    (hr : 0 ≤ r) (hrt : r^2 ≤ (t : ℝ)) :
    ENNReal.ofReal ((2*r)^2*(centerDensityConstant * (t : ℝ)⁻¹)) ≤
      gaussianSquareMass 0 0 t r := by
  apply le_gaussianSquareMass ht hr (by unfold centerDensityConstant; positivity)
  intro x hx y hy
  simp only [sub_zero]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hx' := pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hx) 2
  have hy' := pow_le_pow_left₀ (abs_nonneg y) (abs_le.2 hy) 2
  rw [sq_abs] at hx' hy'
  have hexp : Real.exp (-1) ≤ Real.exp (-(x^2+y^2)/(2*(t : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc
    _ = Real.exp (-1) / (2*Real.pi*(t : ℝ)) := by
      unfold centerDensityConstant
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hexp (by positivity)

private lemma mean_occupation_square_le_away (p q : Ambient 2) (L : ℝ) (hL : 0 ≤ L)
    {r D : ℝ} (hr : 0 ≤ r) (hD : 0 < D)
    (hsep : r+D ≤ |(p-q).ofLp 0| ∨ r+D ≤ |(p-q).ofLp 1|) :
    (∫⁻ γ, centeredOccupation q (centerSquare r) L γ ∂euclideanWiener 2 p) ≤
      ENNReal.ofReal ((2*r)^2*(L/(Real.pi*D^2))) := by
  rw [centeredOccupation_mean_eq p q (measurableSet_centerSquare r)]
  calc
    _ ≤ ∫⁻ t : ℝ in Ioc 0 L, ENNReal.ofReal ((2*r)^2*(1/(Real.pi*D^2))) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      rw [wiener_square_at]
      exact gaussianSquareMass_le_away (Real.toNNReal_pos.2 ht.1) hr hD hsep
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm _ (ENNReal.ofReal L),
        ← ENNReal.ofReal_mul hL]
      congr 1
      ring

private lemma setLIntegral_inv_Ioc {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (∫⁻ s : ℝ in Ioc u 1, ENNReal.ofReal (s⁻¹)) = ENNReal.ofReal (Real.log (1/u)) := by
  have hc : ContinuousOn (fun s : ℝ => s⁻¹) (Icc u 1) :=
    continuousOn_inv₀.mono fun _ hs => ne_of_gt (hu.trans_le hs.1)
  have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc u 1) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (hu.trans ht.1).le),
    ← intervalIntegral.integral_of_le hu1, integral_inv_of_pos hu zero_lt_one]

private lemma mean_occupation_square_center_lower {r u : ℝ} (hr : 0 ≤ r)
    (hu : 0 < u) (hu1 : u ≤ 1) (hru : r^2 ≤ u) :
    ENNReal.ofReal ((2*r)^2 * centerDensityConstant * Real.log (1/u)) ≤
      ∫⁻ γ, centeredOccupation 0 (centerSquare r) 1 γ ∂euclideanWiener 2 0 := by
  rw [centeredOccupation_mean_eq 0 0 (measurableSet_centerSquare r)]
  calc
    _ = ∫⁻ t : ℝ in Ioc u 1, ENNReal.ofReal ((2*r)^2*(centerDensityConstant * t⁻¹)) := by
      have hc : 0 ≤ (2*r)^2 * centerDensityConstant := by
        exact mul_nonneg (sq_nonneg _) centerDensityConstant_pos.le
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := by fun_prop
      rw [ENNReal.ofReal_mul hc, ← setLIntegral_inv_Ioc hu hu1, ← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro t
      rw [← ENNReal.ofReal_mul hc, mul_assoc]
    _ ≤ ∫⁻ t : ℝ in Ioc u 1, euclideanWiener 2 0 {γ | γ t.toNNReal - 0 ∈ centerSquare r} := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      rw [wiener_square_at]
      have ht' : 0 < t := hu.trans ht.1
      have hrt : r^2 ≤ (t.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal t ht'.le]
        exact hru.trans ht.1.le
      have h := gaussianSquareMass_center_lower (Real.toNNReal_pos.2 ht') hr hrt
      simpa only [sub_zero, PiLp.zero_apply, Real.coe_toNNReal t ht'.le] using h
    _ ≤ _ := lintegral_mono_set (show Ioc u 1 ⊆ Ioc (0 : ℝ) 1 from
      fun _ ht => ⟨hu.trans ht.1, ht.2⟩)

/-- A prescribed point has zero probability of being hit by any fixed finite time from
a different starting point in the plane. -/
theorem planarWiener_hitBy_eq_zero {p q : Ambient 2} (hpq : p ≠ q) (T : Time) :
    euclideanWiener 2 p (hitBy q T) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, p.ofLp i ≠ q.ofLp i := by
    by_contra! h
    exact hpq (WithLp.ofLp_injective 2 (funext h))
  let D := |(p-q).ofLp i| / 2
  have hD : 0 < D := by
    apply div_pos _ zero_lt_two
    exact abs_pos.2 (sub_ne_zero.mpr hi)
  let U := ((T : ℝ)+1) / (Real.pi * D^2)
  have hU : 0 < U := by unfold U; positivity
  let μ := euclideanWiener 2 p
  let A := hitBy q T
  by_contra! hμ
  let α := (μ A).toReal
  have hα : 0 < α := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  let M := U / (α * centerDensityConstant) + 1
  have hc : 0 < centerDensityConstant := centerDensityConstant_pos
  have hM : 0 < M := by unfold M; positivity
  let u := Real.exp (-M)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hM.le)
  let r := min D (Real.sqrt u)
  have hr : 0 < r := lt_min hD (Real.sqrt_pos.2 hu)
  have hrD : r ≤ D := min_le_left _ _
  have hru : r^2 ≤ u :=
    (pow_le_pow_left₀ hr.le (min_le_right D (Real.sqrt u)) 2).trans_eq (Real.sq_sqrt hu.le)
  have hsep : r+D ≤ |(p-q).ofLp 0| ∨ r+D ≤ |(p-q).ofLp 1| := by
    have h : r + D ≤ |(p-q).ofLp i| := by dsimp [D] at hrD ⊢; linarith
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
  have hL : 0 ≤ (T : ℝ)+1 := by positivity
  have hUpper := mean_occupation_square_le_away p q ((T : ℝ)+1) hL hr.le hD hsep
  have hLower := mean_occupation_square_center_lower hr.le hu hu1 hru
  have hLog : Real.log (1/u) = M := by
    rw [one_div, Real.log_inv]
    simp [u]
  rw [hLog] at hLower
  have hMul : μ A * ENNReal.ofReal ((2*r)^2 * centerDensityConstant * M) ≤
      μ A * ∫⁻ γ, centeredOccupation 0 (centerSquare r) 1 γ ∂euclideanWiener 2 0 := by
    gcongr
  have h := hMul.trans
    ((hitBy_mul_mean_occupation_le p q T (measurableSet_centerSquare r)).trans hUpper)
  change μ A * ENNReal.ofReal ((2*r)^2 * centerDensityConstant * M) ≤
    ENNReal.ofReal ((2*r)^2 * U) at h
  have hAlpha : ENNReal.ofReal α = μ A := ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hAlpha, ← ENNReal.ofReal_mul hα.le] at h
  have hReal := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ (2*r)^2*U)).1 h
  have hStrict : U < α * centerDensityConstant * M := by
    unfold M
    rw [mul_add, mul_div_cancel₀ _ (mul_pos hα hc).ne', mul_one]
    exact lt_add_of_pos_right _ (mul_pos hα hc)
  have hbad := mul_lt_mul_of_pos_left hStrict (show 0 < (2*r)^2 by positivity)
  nlinarith only [hbad, hReal]

/-- Planar Brownian motion started off a prescribed point almost surely never hits it. -/
theorem planarWiener_ae_avoids_point {p q : Ambient 2} (hpq : p ≠ q) :
    ∀ᵐ γ ∂euclideanWiener 2 p, ∀ t : Time, γ t ≠ q := by
  have hN (n : ℕ) : ∀ᵐ γ ∂euclideanWiener 2 p, γ ∉ hitBy q (n : Time) := by
    apply ae_iff.2
    simpa only [not_not, Set.ofPred_mem_eq] using planarWiener_hitBy_eq_zero hpq (n : Time)
  filter_upwards [ae_all_iff.2 hN] with γ hγ
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  apply hγ n
  exact (exitTime_le_iff_exists isClosed_singleton.isOpen_compl γ (n : Time)).2
      ⟨t, hn, by simpa using ht⟩


/-- Three-dimensional Brownian motion started off a line parallel to the last coordinate
almost surely never hits that line. -/
theorem euclideanWiener_ae_avoids_lastAxisLine {p : Ambient 3} {q : Ambient 2}
    (h : dropLast p ≠ q) :
    ∀ᵐ γ ∂euclideanWiener 3 p, ∀ t : Time, dropLast (γ t) ≠ q := by
  have hproj : MeasurePreserving (dropPath (n := 2))
      (euclideanWiener 3 p) (euclideanWiener 2 (dropLast p)) :=
    ⟨measurable_dropPath 2, wiener_projection p⟩
  exact hproj.quasiMeasurePreserving.ae (planarWiener_ae_avoids_point h)

end

end Harmonic
