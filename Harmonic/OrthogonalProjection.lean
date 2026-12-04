module

public import Harmonic.PolarPoint
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthonormal projections of Euclidean Wiener paths

Orthonormal rows preserve the covariance of the centered finite Brownian samples.
The projected samples therefore have the same Gaussian law as the canonical Wiener
samples in the target dimension, and finite samples determine the continuous path law.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

@[expose] public section

namespace Harmonic

noncomputable section

/-- Read the inner products against a family of rows as Euclidean coordinates. -/
def rowProjection {n k : ℕ} (rows : Fin k → Ambient n) : Ambient n →L[ℝ] Ambient k :=
  ({ toFun := fun x => WithLp.toLp 2 (fun i => inner ℝ (rows i) x)
     map_add' := by
       intro x y
       apply WithLp.ofLp_injective 2
       funext i
       simp [inner_add_right]
     map_smul' := by
       intro r x
       apply WithLp.ofLp_injective 2
       funext i
       simp [inner_smul_right] } : Ambient n →ₗ[ℝ] Ambient k).toContinuousLinearMap

@[simp] theorem rowProjection_apply {n k : ℕ} (rows : Fin k → Ambient n)
    (x : Ambient n) (i : Fin k) :
    (rowProjection rows x).ofLp i = inner ℝ (rows i) x := rfl

/-- Apply the same row projection at every time of a continuous path. -/
def rowProjectionPath {n k : ℕ} (rows : Fin k → Ambient n)
    (γ : Path (Ambient n)) : Path (Ambient k) :=
  ⟨fun t => rowProjection rows (γ t), (rowProjection rows).continuous.comp γ.continuous⟩

@[simp] theorem rowProjectionPath_apply {n k : ℕ} (rows : Fin k → Ambient n)
    (γ : Path (Ambient n)) (t : Time) :
    rowProjectionPath rows γ t = rowProjection rows (γ t) := rfl

theorem measurable_rowProjectionPath {n k : ℕ} (rows : Fin k → Ambient n) :
    Measurable (rowProjectionPath rows) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (rowProjection rows).continuous.measurable.comp (ContinuousMap.measurable_eval t)

private def sample {n : ℕ} (p : Ambient n) (I : Finset Time)
    (i : Fin n) (γ : Path (Ambient n)) (t : I) : ℝ :=
  (γ t - p).ofLp i

private lemma sample_measurable {n : ℕ} (p : Ambient n) (I : Finset Time) (i : Fin n) :
    Measurable (sample p I i) :=
  Measurable.of_eval fun t =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp
      ((ContinuousMap.measurable_eval (t : Time)).sub measurable_const)

private lemma sample_measurePreserving {n : ℕ} (p : Ambient n) (I : Finset Time) (i : Fin n) :
    MeasurePreserving (sample p I i) (euclideanWiener n p) (projectiveFamily I) := by
  have h : MeasurePreserving (fun γ i => sample p I i γ)
      (euclideanWiener n p) (Measure.pi fun _ : Fin n => projectiveFamily I) :=
    ⟨Measurable.of_eval (sample_measurable p I), euclideanWiener_finset_law p I⟩
  exact (measurePreserving_eval (fun _ : Fin n => projectiveFamily I) i).comp h

private lemma sample_indep {n : ℕ} (p : Ambient n) (I : Finset Time) :
    iIndepFun (sample p I) (euclideanWiener n p) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (sample_measurable p I i).aemeasurable)).2
  exact (euclideanWiener_finset_law p I).trans
    (congrArg Measure.pi (funext fun i => (sample_measurePreserving p I i).map_eq.symm))

private lemma sample_gaussian {n : ℕ} (p : Ambient n) (I : Finset Time) :
    HasGaussianLaw (fun γ i => sample p I i γ) (euclideanWiener n p) :=
  (sample_indep p I).hasGaussianLaw fun i => (sample_measurePreserving p I i).hasLaw.hasGaussianLaw

private lemma sample_eval_gaussian {n : ℕ} (p : Ambient n) (I : Finset Time) (i : Fin n) (t : I) :
    HasLaw (fun γ => sample p I i γ t) (gaussianReal 0 t) (euclideanWiener n p) :=
  (measurePreserving_eval_projectiveFamily t).hasLaw.comp (sample_measurePreserving p I i).hasLaw

private lemma sample_mean {n : ℕ} (p : Ambient n) (I : Finset Time) (i : Fin n) (t : I) :
    (∫ γ, sample p I i γ t ∂euclideanWiener n p) = 0 := by
  rw [(sample_eval_gaussian p I i t).integral_eq, integral_id_gaussianReal]

private lemma sample_covariance {n : ℕ} (p : Ambient n) (I : Finset Time)
    (i j : Fin n) (s t : I) :
    cov[fun γ => sample p I i γ s, fun γ => sample p I j γ t; euclideanWiener n p] =
      if i = j then (min (s : Time) t : ℝ) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, (sample_measurePreserving p I i).hasLaw.covariance_fun_comp
        (f := fun f => f s) (g := fun f => f t)
        (measurable_pi_apply s).aemeasurable (measurable_pi_apply t).aemeasurable,
      covariance_eval_projectiveFamily]
    exact NNReal.coe_min _ _
  · rw [ite_eq_right hij]
    have hind := (sample_indep p I).indepFun hij
    have hind' := hind.comp (measurable_pi_apply s) (measurable_pi_apply t)
    exact hind'.covariance_eq_zero
      (sample_eval_gaussian p I i s).hasGaussianLaw.memLp_two
      (sample_eval_gaussian p I j t).hasGaussianLaw.memLp_two

private def mixSamples {n k : ℕ} (rows : Fin k → Ambient n) (I : Finset Time) :
    ((i : Fin n) → I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k × I) :=
  ({ toFun := fun z => WithLp.toLp 2 (fun (v : Fin k × I) =>
       ∑ i, (rows v.1).ofLp i * z i v.2)
     map_add' := by
       intro x y
       apply WithLp.ofLp_injective 2
       funext v
       simp [mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intro r x
       apply WithLp.ofLp_injective 2
       funext v
       simp [Finset.mul_sum, mul_left_comm] } : _ →ₗ[ℝ] _).toContinuousLinearMap

private def coordinateSamples {n : ℕ} (I : Finset Time) :
    ((i : Fin n) → I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × I) :=
  ({ toFun := fun z => WithLp.toLp 2 (fun (v : Fin n × I) => z v.1 v.2)
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : _ →ₗ[ℝ] _).toContinuousLinearMap

private lemma inner_eq_sum_coordinates {n : ℕ} (a b : Ambient n) :
    inner ℝ a b = ∑ i, a.ofLp i * b.ofLp i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

private lemma projected_sample_eq {n k : ℕ} (rows : Fin k → Ambient n)
    (p : Ambient n) (I : Finset Time) (γ : Path (Ambient n)) (v : Fin k × I) :
    (mixSamples rows I (fun i => sample p I i γ)).ofLp v =
      sample (rowProjection rows p) I v.1 (rowProjectionPath rows γ) v.2 := by
  change (∑ i, (rows v.1).ofLp i * (γ v.2 - p).ofLp i) =
    (rowProjection rows (γ v.2) - rowProjection rows p).ofLp v.1
  rw [← map_sub, rowProjection_apply, inner_eq_sum_coordinates]

private lemma mix_mean {n k : ℕ} (rows : Fin k → Ambient n) (p : Ambient n)
    (I : Finset Time) (v : Fin k × I) :
    (∫ γ, ∑ i, (rows v.1).ofLp i * sample p I i γ v.2 ∂euclideanWiener n p) = 0 := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, sample_mean, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact (sample_eval_gaussian p I i v.2).hasGaussianLaw.integrable.const_mul _

private lemma mix_covariance {n k : ℕ} {rows : Fin k → Ambient n}
    (hrows : Orthonormal ℝ rows) (p : Ambient n) (I : Finset Time) (v w : Fin k × I) :
    cov[fun γ => ∑ i, (rows v.1).ofLp i * sample p I i γ v.2,
      fun γ => ∑ i, (rows w.1).ofLp i * sample p I i γ w.2; euclideanWiener n p] =
        if v.1 = w.1 then (min (v.2 : Time) w.2 : ℝ) else 0 := by
  classical
  let c : ℝ := min (v.2 : Time) w.2
  let a (i : Fin n) := (rows v.1).ofLp i
  let b (i : Fin n) := (rows w.1).ofLp i
  have hmem (i : Fin n) (t : I) (d : ℝ) : MemLp (fun γ => d * sample p I i γ t) 2
      (euclideanWiener n p) :=
    (sample_eval_gaussian p I i t).hasGaussianLaw.memLp_two.const_mul d
  change cov[fun γ => ∑ i, a i * sample p I i γ v.2,
    fun γ => ∑ i, b i * sample p I i γ w.2; euclideanWiener n p] =
      if v.1 = w.1 then c else 0
  rw [covariance_fun_sum_fun_sum (fun i => hmem i v.2 (a i)) (fun i => hmem i w.2 (b i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, sample_covariance]
  calc
    _ = ∑ i, (a i * b i) * c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [mul_assoc, c]
      · intro j _ hij
        simp [ite_eq_right hij.symm]
      · simp
    _ = (∑ i, a i * b i) * c := by rw [Finset.sum_mul]
    _ = _ := by
      have hinner : (∑ i, a i * b i) = inner ℝ (rows v.1) (rows w.1) :=
        (inner_eq_sum_coordinates _ _).symm
      rw [hinner, (orthonormal_iff_ite.mp hrows) v.1 w.1]
      split_ifs <;> simp

private lemma gaussian_samples_eq_of_moments
    {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (hmean : ∀ i, (∫ ω, (X ω).ofLp i ∂μ) = ∫ ω, (Y ω).ofLp i ∂ν)
    (hcov : ∀ i j, cov[fun ω => (X ω).ofLp i, fun ω => (X ω).ofLp j; μ] =
      cov[fun ω => (Y ω).ofLp i, fun ω => (Y ω).ofLp j; ν]) :
    μ.map X = ν.map Y := by
  have : IsGaussian (μ.map X) := hX.isGaussian_map
  have : IsGaussian (ν.map Y) := hY.isGaussian_map
  apply IsGaussian.ext
  · apply WithLp.ofLp_injective 2
    funext i
    let e := PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i
    change e (∫ z : EuclideanSpace ℝ ι, z ∂μ.map X) =
      e (∫ z : EuclideanSpace ℝ ι, z ∂ν.map Y)
    rw [← e.integral_comp_id_comm IsGaussian.integrable_id,
      ← e.integral_comp_id_comm IsGaussian.integrable_id]
    change (∫ ω, e ω ∂μ.map X) = ∫ ω, e ω ∂ν.map Y
    rw [integral_map hX.aemeasurable e.continuous.aestronglyMeasurable,
      integral_map hY.aemeasurable e.continuous.aestronglyMeasurable]
    exact hmean i
  · apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    have hXm (i : ι) : MemLp (fun ω => (X ω).ofLp i) 2 μ :=
      (hX.map_fun (PiLp.proj 2 (fun _ : ι => ℝ) i)).memLp_two
    have hYm (i : ι) : MemLp (fun ω => (Y ω).ofLp i) 2 ν :=
      (hY.map_fun (PiLp.proj 2 (fun _ : ι => ℝ) i)).memLp_two
    rw [show X = (fun ω => WithLp.toLp 2 (fun i => (X ω).ofLp i)) from rfl,
      show Y = (fun ω => WithLp.toLp 2 (fun i => (Y ω).ofLp i)) from rfl,
      covarianceBilin_apply_pi hXm, covarianceBilin_apply_pi hYm]
    simp_rw [hcov]

private lemma mixSamples_law {n k : ℕ} {rows : Fin k → Ambient n}
    (hrows : Orthonormal ℝ rows) (p : Ambient n) (I : Finset Time) :
    (euclideanWiener n p).map (fun γ => mixSamples rows I (fun i => sample p I i γ)) =
      (euclideanWiener k (rowProjection rows p)).map
        (fun γ => coordinateSamples I (fun i => sample (rowProjection rows p) I i γ)) := by
  let p' := rowProjection rows p
  apply gaussian_samples_eq_of_moments
  · exact (sample_gaussian p I).map_fun (mixSamples rows I)
  · exact (sample_gaussian p' I).map_fun (coordinateSamples I)
  · intro i
    exact (mix_mean rows p I i).trans (sample_mean p' I i.1 i.2).symm
  · intro i j
    exact (mix_covariance hrows p I i j).trans (sample_covariance p' I i.1 j.1 i.2 j.2).symm

private lemma continuousPath_law_eq {k : ℕ} {μ ν : Measure (Path (Ambient k))}
    [IsFiniteMeasure ν]
    (h : ∀ I : Finset Time, μ.map (fun γ => I.restrict (fun t => γ t)) =
      ν.map (fun γ => I.restrict (fun t => γ t))) :
    μ = ν := by
  let evalPath : Path (Ambient k) → Time → Ambient k := fun γ t => γ t
  have hm : Measurable evalPath := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  let P (I : Finset Time) := ν.map (I.restrict ∘ evalPath)
  have : ∀ I, IsFiniteMeasure (P I) := fun _ => ν.isFiniteMeasure_map _
  have hP : IsProjectiveLimit (μ.map evalPath) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    exact h I
  have hQ : IsProjectiveLimit (ν.map evalPath) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
  have hp : MeasurableSpace.comap evalPath inferInstance = ContinuousMap.measurableSpace := by
    rw [show evalPath = (fun γ t => γ t) from rfl, MeasurableSpace.comap_process_pi,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  ext S hS
  have hSc : MeasurableSet[MeasurableSpace.comap evalPath inferInstance] S := hp.symm ▸ hS
  obtain ⟨U, hU, rfl⟩ := hSc
  rw [← Measure.map_apply hm hU, ← Measure.map_apply hm hU, hP.unique hQ]

/-- Applying orthonormal rows to Wiener paths gives the canonical Wiener law in those rows,
started at the corresponding projection of the original pole. -/
theorem map_rowProjectionPath_euclideanWiener {n k : ℕ} {rows : Fin k → Ambient n}
    (hrows : Orthonormal ℝ rows) (p : Ambient n) :
    (euclideanWiener n p).map (rowProjectionPath rows) =
      euclideanWiener k (rowProjection rows p) := by
  apply continuousPath_law_eq
  intro I
  let p' := rowProjection rows p
  let decode (z : EuclideanSpace ℝ (Fin k × I)) (t : I) :=
    p' + WithLp.toLp 2 (fun i => z.ofLp (i,t))
  have hd : Measurable decode := by
    apply Measurable.of_eval
    intro t
    refine measurable_const.add ((PiLp.continuous_toLp 2 _).measurable.comp ?_)
    exact Measurable.of_eval fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin k × I => ℝ) (i,t)).measurable
  have hX : Measurable (fun γ => mixSamples rows I (fun i => sample p I i γ)) :=
    (mixSamples rows I).continuous.measurable.comp (Measurable.of_eval (sample_measurable p I))
  have hY : Measurable (fun γ => coordinateSamples I (fun i => sample p' I i γ)) :=
    (coordinateSamples I).continuous.measurable.comp (Measurable.of_eval (sample_measurable p' I))
  have h := congrArg (fun μ => μ.map decode) (mixSamples_law hrows p I)
  rw [Measure.map_map hd hX, Measure.map_map hd hY] at h
  have heX : decode ∘ (fun γ => mixSamples rows I (fun i => sample p I i γ)) =
      (fun γ => I.restrict (fun t => (rowProjectionPath rows γ) t)) := by
    funext γ t
    apply WithLp.ofLp_injective 2
    funext i
    change p'.ofLp i + (mixSamples rows I (fun j => sample p I j γ)).ofLp (i,t) =
      (rowProjectionPath rows γ t).ofLp i
    rw [projected_sample_eq]
    change p'.ofLp i + ((rowProjectionPath rows γ t).ofLp i - p'.ofLp i) =
      (rowProjectionPath rows γ t).ofLp i
    ring
  have heY : decode ∘ (fun γ => coordinateSamples I (fun i => sample p' I i γ)) =
      (fun (γ : Path (Ambient k)) => I.restrict (fun t => γ t)) := by
    funext γ t
    apply WithLp.ofLp_injective 2
    funext i
    change p'.ofLp i + ((γ t).ofLp i - p'.ofLp i) = (γ t).ofLp i
    ring
  rw [heX, heY] at h
  have hm : Measurable (fun (γ : Path (Ambient k)) => I.restrict (fun t => γ t)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval (t : Time)
  rw [Measure.map_map hm (measurable_rowProjectionPath rows)]
  exact h

/-- A prescribed affine line in three-dimensional Euclidean space is almost surely avoided
by Wiener paths started outside the line, including lines tilted with respect to the axes. -/
theorem euclideanWiener_ae_avoids_affineLine {p q v : Ambient 3} (hv : v ≠ 0)
    (hp : p-q ∉ ℝ ∙ v) :
    ∀ᵐ γ ∂euclideanWiener 3 p, ∀ t : Time, γ t - q ∉ ℝ ∙ v := by
  let S := ℝ ∙ v
  have : Fact (Module.finrank ℝ (Ambient 3) = 2 + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv
  let rows (i : Fin 2) : Ambient 3 := b i
  have hrows : Orthonormal ℝ rows := by
    apply (orthonormal_iff_ite).2
    intro i j
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  let R := rowProjection rows
  have hker (x : Ambient 3) : R x = 0 ↔ x ∈ S := by
    constructor
    · intro hx
      have hz (i : Fin 2) : inner ℝ (rows i) x = 0 := by
        have h := congrArg (fun z : Ambient 2 => z.ofLp i) hx
        simpa only [R, rowProjection_apply, PiLp.zero_apply] using h
      have hx' : x ∈ Sᗮᗮ := by
        apply (Sᗮ.mem_orthogonal x).2
        intro u hu
        let u' : Sᗮ := ⟨u, hu⟩
        have hu_sum : (∑ i, inner ℝ (b i) u' • rows i) = u := by
          have h := congrArg (fun z : Sᗮ => (z : Ambient 3)) (b.sum_repr' u')
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
        rw [← hu_sum, sum_inner]
        simp [inner_smul_left, hz]
      rwa [S.orthogonal_orthogonal] at hx'
    · intro hx
      apply WithLp.ofLp_injective 2
      funext i
      change inner ℝ (rows i) x = 0
      exact Submodule.inner_left_of_mem_orthogonal hx (b i).property
  have hp' : R p ≠ R q := by
    intro hp'
    apply hp
    apply (hker (p-q)).1
    rw [map_sub, hp', sub_self]
  have hPres : MeasurePreserving (rowProjectionPath rows)
      (euclideanWiener 3 p) (euclideanWiener 2 (R p)) :=
    ⟨measurable_rowProjectionPath rows, map_rowProjectionPath_euclideanWiener hrows p⟩
  have hav := hPres.quasiMeasurePreserving.ae (planarWiener_ae_avoids_point hp')
  filter_upwards [hav] with γ hγ
  intro t ht
  apply hγ t
  change R (γ t) = R q
  have h0 := (hker (γ t - q)).2 ht
  exact sub_eq_zero.1 (by simpa only [map_sub] using h0)

end

end Harmonic
