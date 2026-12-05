module

public import ABG4.RellichWeightedTube

/-!
# Summable majorants on edge tubes and vertex balls
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The measurable part of a longitudinal weight supported in a rigid
tube. Absolute length and angular orientation stay in physical units. -/
def edgeTubeMajorant (e : WedgePoint ≃ᵃⁱ[ℝ] E) (A a b γ : ℝ) (g : ℝ → ℝ)
    (ρ : ℝ) : E → ℝ :=
  let q := wedgeVolumeChart e
  (q '' (closedBall (0 : ℂ) (A * ρ) ×ˢ Icc a b)).indicator
    (fun x ↦ ρ^γ * g (q.symm x).2)

theorem integrable_edgeTubeMajorant (e : WedgePoint ≃ᵃⁱ[ℝ] E) (A a b γ ρ : ℝ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b)) :
    Integrable (edgeTubeMajorant e A a b γ g ρ) := by
  let q := wedgeVolumeChart e
  let D := closedBall (0 : ℂ) (A*ρ)
  let T := Icc a b
  let W := D ×ˢ T
  let h := fun x : E ↦ ρ^γ * g (q.symm x).2
  have hMeas : MeasurableSet (q '' W) := ((isCompact_closedBall _ _).prod isCompact_Icc)
    |>.image q.continuous |>.measurableSet
  change Integrable ((q '' W).indicator h)
  rw [integrable_indicator_iff hMeas]
  change Integrable h (volume.restrict (q '' W))
  have hPres := (measurePreserving_wedgeVolumeChart e).restrict_image_emb q.measurableEmbedding W
  rw [← hPres.integrable_comp_emb q.measurableEmbedding]
  have he : h ∘ q = (fun z : ℂ × ℝ ↦ ρ^γ * g z.2) := by
    funext z
    simp [h]
  rw [he]
  change Integrable (fun z : ℂ × ℝ ↦ ρ^γ * g z.2) (volume.restrict (D ×ˢ T))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have hDi : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) D :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  simpa [one_mul] using hDi.mul_prod (hg.const_mul (ρ^γ))

/-- The edge majorant has total mass little-o of the cubic radius. -/
theorem tendsto_edgeTubeMajorant (e : WedgePoint ≃ᵃⁱ[ℝ] E) {A a b γ : ℝ}
    (hA : 0 ≤ A) (hγ : 1 < γ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b)) (hg₀ : ∀ t, 0 ≤ g t) :
    Tendsto (fun ρ ↦ (∫ x, edgeTubeMajorant e A a b γ g ρ x) / ρ^3)
      (𝓝[>] 0) (𝓝 0) := by
  let q := wedgeVolumeChart e
  let W (ρ : ℝ) := closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b
  let f (ρ : ℝ) (z : ℂ × ℝ) := ρ^γ * g z.2
  have hF (ρ : ℝ) : IntegrableOn (f ρ) (W ρ) := by
    have hDi : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) (closedBall 0 (A*ρ)) :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    change Integrable (f ρ) (volume.restrict (closedBall 0 (A*ρ) ×ˢ Icc a b))
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    simpa [f] using hDi.mul_prod (hg.const_mul (ρ^γ))
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hLim := tendsto_weighted_tube_leakage hA hγ f hg (Eventually.of_forall hF)
    (hp.mono fun ρ hρ ↦ ae_of_all _ fun z ↦
      mul_nonneg (Real.rpow_nonneg hρ.le _) (hg₀ z.2))
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
  refine hLim.congr ?_
  intro ρ
  let h := fun x : E ↦ ρ^γ * g (q.symm x).2
  have hMeas : MeasurableSet (q '' W ρ) := ((isCompact_closedBall _ _).prod isCompact_Icc)
    |>.image q.continuous |>.measurableSet
  change (∫ z in W ρ, f ρ z) / ρ^3 = (∫ x, (q '' W ρ).indicator h x) / ρ^3
  rw [integral_indicator hMeas,
    (measurePreserving_wedgeVolumeChart e).setIntegral_image_emb q.measurableEmbedding]
  simp [f,h,q]

/-- If a nonnegative integrable function on a collar is bounded by a
finite sum of nonnegative physical majorants whose masses are little-o
of the cubed radius, the collar integral has the same limit. -/
theorem tendsto_collar_value_of_integral_majorants {ι : Type*} [Fintype ι]
    (S : ℝ → Set E) {f : E → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (m : ι → ℝ → E → ℝ)
    (hS : ∀ᶠ ρ : ℝ in 𝓝[>] 0, MeasurableSet (S ρ))
    (hI : ∀ i, ∀ᶠ ρ : ℝ in 𝓝[>] 0, Integrable (m i ρ))
    (hDom : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume,
      (S ρ).indicator f x ≤ ∑ i, m i ρ x)
    (hLim : ∀ i, Tendsto (fun ρ ↦ (∫ x, m i ρ x) / ρ^3) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ ↦ (∫ x in S ρ, f x) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hd : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (∫ x in S ρ, f x) / ρ^3 ≤ ∑ i, (∫ x, m i ρ x) / ρ^3 := by
    filter_upwards [hp,hS,eventually_all.mpr hI,hDom] with ρ hρ hs hi hD
    have hiSum : Integrable (fun x ↦ ∑ i, m i ρ x) :=
      integrable_finsetSum _ fun i _ ↦ hi i
    have hfi : Integrable ((S ρ).indicator f) :=
      hiSum.mono_nonneg (hf.indicator hs).aestronglyMeasurable
        (ae_of_all _ (indicator_nonneg fun x _ ↦ hf₀ x)) hD
    have hB := integral_mono_ae hfi hiSum hD
    rw [integral_indicator hs,integral_finsetSum _ fun i _ ↦ hi i] at hB
    exact (div_le_div_of_nonneg_right hB (by positivity)).trans_eq (Finset.sum_div _ _ _)
  refine squeeze_zero' (hp.mono fun ρ hρ ↦ div_nonneg (integral_nonneg hf₀) (by positivity)) hd ?_
  simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hLim i)

/-- Constant Hölder majorant on a shrinking ball at a junction. -/
def vertexBallMajorant (a : EuclideanSpace ℝ (Fin 3)) (A β C ρ : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  (closedBall a (A*ρ)).indicator (fun _ ↦ C * ρ^(2*β))

theorem integrable_vertexBallMajorant (a : EuclideanSpace ℝ (Fin 3)) (A β C ρ : ℝ) :
    Integrable (vertexBallMajorant a A β C ρ) := by
  have h : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ C * ρ^(2*β))
      (closedBall a (A*ρ)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact h.integrable_indicator isClosed_closedBall.measurableSet

/-- The vertex majorant has total mass little-o of the cubic radius. -/
theorem tendsto_vertexBallMajorant (a : EuclideanSpace ℝ (Fin 3)) {A β C : ℝ}
    (hA : 0 ≤ A) (hβ : 0 < β) :
    Tendsto (fun ρ ↦ (∫ x, vertexBallMajorant a A β C ρ x) / ρ^3)
      (𝓝[>] 0) (𝓝 0) := by
  have hPow : Tendsto (fun ρ : ℝ ↦ ρ^(2*β)) (𝓝[>] 0) (𝓝 0) := by
    have hPos : 0 < 2*β := by positivity
    simpa only [ContinuousWithinAt, Real.zero_rpow hPos.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hPos.le)).continuousWithinAt (s := Ioi 0)
  have h := hPow.const_mul (Real.pi * 4/3 * (A^3*C))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin] with ρ hρ
  rw [vertexBallMajorant,integral_indicator isClosed_closedBall.measurableSet,
    setIntegral_const,smul_eq_mul,Measure.real,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg hA hρ.le),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- A pointwise covering by the verified edge and vertex powers suffices
for the true collar squared-value limit needed for Rellich. -/
theorem tendsto_collar_value_of_wedge_and_vertex_majorants
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → WedgePoint ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : κ → EuclideanSpace ℝ (Fin 3))
    {A a b γ B β C : ℝ} (hA : 0 ≤ A) (hγ : 1 < γ) (hB : 0 ≤ B) (hβ : 0 < β)
    (g : ι → ℝ → ℝ) (hg : ∀ i, IntegrableOn (g i) (Icc a b))
    (hg₀ : ∀ i t, 0 ≤ g i t)
    (S : ℝ → Set (EuclideanSpace ℝ (Fin 3))) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : Measurable u) (hS : ∀ᶠ ρ : ℝ in 𝓝[>] 0, MeasurableSet (S ρ))
    (hDom : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume,
      (S ρ).indicator (fun y ↦ (u y)^2) x ≤
        (∑ i, edgeTubeMajorant (e i) A a b γ (g i) ρ x) +
        (∑ j, vertexBallMajorant (p j) B β C ρ x)) :
    Tendsto (fun ρ ↦ (∫ x in S ρ, (u x)^2) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  let m : ι ⊕ κ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    Sum.elim (fun i ↦ edgeTubeMajorant (e i) A a b γ (g i))
      (fun j ↦ vertexBallMajorant (p j) B β C)
  have hI (i : ι ⊕ κ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Integrable (m i ρ) := by
    apply Eventually.of_forall
    intro ρ
    cases i with
    | inl i => exact integrable_edgeTubeMajorant (e i) A a b γ ρ (hg i)
    | inr j => exact integrable_vertexBallMajorant (p j) B β C ρ
  have hLim (i : ι ⊕ κ) : Tendsto (fun ρ ↦ (∫ x, m i ρ x) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
    cases i with
    | inl i => exact tendsto_edgeTubeMajorant (e i) hA hγ (hg i) (hg₀ i)
    | inr j => exact tendsto_vertexBallMajorant (p j) hB hβ
  apply tendsto_collar_value_of_integral_majorants S (hu.pow_const 2) (fun _ ↦ sq_nonneg _)
    m hS hI _ hLim
  simpa only [Fintype.sum_sum_type,m,Sum.elim_inl,Sum.elim_inr] using hDom

#print axioms integrable_edgeTubeMajorant
#print axioms tendsto_edgeTubeMajorant
#print axioms tendsto_collar_value_of_integral_majorants
#print axioms integrable_vertexBallMajorant
#print axioms tendsto_vertexBallMajorant
#print axioms tendsto_collar_value_of_wedge_and_vertex_majorants

end
end ABG4.Rellich
