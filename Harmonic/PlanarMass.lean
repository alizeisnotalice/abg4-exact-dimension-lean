module

public import Harmonic.CorkscrewEscape
public import Harmonic.PlanarExit

/-! Uniform bounds for the first-exit mass of entrance from the horizontal plane. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

@[expose] public section

namespace Harmonic

/-- Above a horizontal lower bound, every sufficiently large scale centered on
the entrance plane supplies an explicit exterior ball of relative radius one quarter. -/
theorem shallow_lowerPlane_exteriorBall {n : ℕ} {D : Set (Ambient (n + 1))}
    {H r : ℝ} (hr : 0 < r) (hScale : 4 * H ≤ r)
    (hLower : ∀ y ∈ D, -H ≤ y.ofLp (Fin.last n)) (x : Ambient n) :
    ∃ z : Ambient (n + 1), dist z (planeEmbed x) ≤ r ∧
      ball z ((1 / 4 : ℝ) * r) ⊆ Dᶜ := by
  let v : Ambient (n + 1) := PiLp.single 2 (Fin.last n) (r / 2)
  let z : Ambient (n + 1) := planeEmbed x - v
  have hv : ‖v‖ = r / 2 := by
    dsimp only [v]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by norm_num))]
  have hLast : z.ofLp (Fin.last n) = -(r / 2) := by
    simp [z, v, planeEmbed]
  refine ⟨z, ?_, ?_⟩
  · rw [dist_eq_norm, show z - planeEmbed x = -v by dsimp [z]; abel, norm_neg, hv]
    linarith
  · intro y hy hyD
    have hyDist : dist y z < (1 / 4 : ℝ) * r := mem_ball.mp hy
    have hyLast : y.ofLp (Fin.last n) - z.ofLp (Fin.last n) ≤ dist y z := by
      refine (le_abs_self _).trans ?_
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z (Fin.last n)
    linarith [hLower y hyD]

/-- Uniform displacement bounds for actual first exit from a domain bounded
below by a plane. An entrance point outside the domain has zero displacement. -/
theorem planar_entrance_exit_displacement (n : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ {D : Set (Ambient (n + 1))}, IsOpen D →
        ∀ {H r : ℝ}, 0 < r → 4 * H ≤ r →
          (∀ y ∈ D, -H ≤ y.ofLp (Fin.last n)) →
          ∀ (x : Ambient n) (k : ℕ),
            harmonicMeasure D (planeEmbed x) (closedBall (planeEmbed x) (r * L ^ k))ᶜ
              ≤ q ^ k := by
  obtain ⟨L, hL, q, hq, hqOne, hShell⟩ :=
    exteriorBall_exit_displacement_of_ae_finite (n := n + 1) (Nat.zero_lt_succ n)
      (a := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨L, hL, q, hq, hqOne, ?_⟩
  intro D hD H r hr hScale hLower x k
  have hLpos : 0 < L := zero_lt_one.trans hL
  by_cases hp : planeEmbed x ∈ D
  · refine hShell hD
      (fun y => euclideanWiener_ae_finiteExit_of_lower_coordinate_bound y (Fin.last n) hLower)
      hr ⟨hp, mem_ball_self hr⟩ k ?_
    intro j _
    have hScale' : 4 * H ≤ r * L ^ j := by
      calc
        4 * H ≤ r := hScale
        _ ≤ r * L ^ j := le_mul_of_one_le_right hr.le (one_le_pow₀ hL.le)
    exact shallow_lowerPlane_exteriorBall (mul_pos hr (pow_pos hLpos j)) hScale' hLower x
  · have hBall : planeEmbed x ∈ closedBall (planeEmbed x) (r * L ^ k) :=
      mem_closedBall_self (mul_nonneg hr.le (pow_nonneg hLpos.le k))
    rw [harmonicMeasure_of_notMem hD hp, Measure.dirac_apply' _ isClosed_closedBall.measurableSet.compl,
      indicator_of_notMem (notMem_compl_iff.mpr hBall)]
    exact zero_le

private theorem planar_entrance_integral_bounds_of_tail {n : ℕ} {D A : Set (Ambient (n + 1))}
    (hD : IsOpen D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : MeasurableSet Q) (hA : MeasurableSet A)
    {R : ℝ} {δ : ℝ≥0∞} (hContain : ∀ x ∈ Q, closedBall (planeEmbed x) R ⊆ A)
    (hTail : ∀ x ∈ Q, harmonicMeasure D (planeEmbed x) (closedBall (planeEmbed x) R)ᶜ ≤ δ) :
    volume Q * (1 - δ) ≤ (∫⁻ x in Q, harmonicMeasure D (planeEmbed x) A) ∧
      (∫⁻ x in Q, harmonicMeasure D (planeEmbed x) Aᶜ) ≤ volume Q * δ := by
  have hLeak (x : Ambient n) (hx : x ∈ Q) : harmonicMeasure D (planeEmbed x) Aᶜ ≤ δ :=
    (measure_mono (compl_subset_compl.mpr (hContain x hx))).trans (hTail x hx)
  have hMass (x : Ambient n) (hx : x ∈ Q) : 1 - δ ≤ harmonicMeasure D (planeEmbed x) A := by
    have : IsProbabilityMeasure (harmonicMeasure D (planeEmbed x)) :=
      firstExitLaw_isProbabilityMeasure hD _
        (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) (Fin.last n) hLower)
    calc
      1 - δ ≤ 1 - harmonicMeasure D (planeEmbed x) Aᶜ := tsub_le_tsub_left (hLeak x hx) 1
      _ = harmonicMeasure D (planeEmbed x) A := by
        rw [← prob_compl_eq_one_sub hA.compl, compl_compl]
  constructor
  · calc
      volume Q * (1 - δ) = ∫⁻ _ : Ambient n in Q, (1 - δ) := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in Q, harmonicMeasure D (planeEmbed x) A :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hQ hMass)
  · calc
      (∫⁻ x in Q, harmonicMeasure D (planeEmbed x) Aᶜ) ≤ ∫⁻ _ : Ambient n in Q, δ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hQ hLeak)
      _ = volume Q * δ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Uniform lower mass of a target containing the prescribed neighborhoods
of entrance points, together with the corresponding leakage bound on the
same planar set. The constants depend only on the ambient dimension. -/
theorem planar_entrance_mass_and_leakage (n : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ {D : Set (Ambient (n + 1))}, IsOpen D →
        ∀ {H : ℝ}, 0 < H → (∀ y ∈ D, -H ≤ y.ofLp (Fin.last n)) →
          ∀ {Q : Set (Ambient n)}, MeasurableSet Q →
            ∀ {A : Set (Ambient (n + 1))}, MeasurableSet A →
              ∀ k : ℕ, (∀ x ∈ Q, closedBall (planeEmbed x) (4 * H * L ^ k) ⊆ A) →
                volume Q * (1 - q ^ k) ≤ (∫⁻ x : Ambient n, harmonicMeasure D (planeEmbed x) A) ∧
                (∫⁻ x in Q, harmonicMeasure D (planeEmbed x) Aᶜ) ≤ volume Q * q ^ k := by
  obtain ⟨L, hL, q, hq, hqOne, hTail⟩ := planar_entrance_exit_displacement n
  refine ⟨L, hL, q, hq, hqOne, ?_⟩
  intro D hD H hH hLower Q hQ A hA k hContain
  have hPoint (x : Ambient n) (_ : x ∈ Q) :
      harmonicMeasure D (planeEmbed x) (closedBall (planeEmbed x) (4 * H * L ^ k))ᶜ ≤ q ^ k :=
    hTail hD (by positivity) le_rfl hLower x k
  obtain ⟨hMass, hLeak⟩ :=
    planar_entrance_integral_bounds_of_tail hD hLower hQ hA hContain hPoint
  exact ⟨hMass.trans (setLIntegral_le_lintegral Q _), hLeak⟩

/-- At one geometric scale the target receives a strictly positive amount of
actual entrance flux as soon as the inner planar set has positive volume. -/
theorem planar_entrance_mass_positive (n : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c ≤ 1 ∧
      ∀ {D : Set (Ambient (n + 1))}, IsOpen D →
        ∀ {H : ℝ}, 0 < H → (∀ y ∈ D, -H ≤ y.ofLp (Fin.last n)) →
          ∀ {Q : Set (Ambient n)}, MeasurableSet Q → 0 < volume Q →
            ∀ {A : Set (Ambient (n + 1))}, MeasurableSet A →
              (∀ x ∈ Q, closedBall (planeEmbed x) (4 * H * L) ⊆ A) →
                0 < volume Q * c ∧
                  volume Q * c ≤ (∫⁻ x : Ambient n, harmonicMeasure D (planeEmbed x) A) := by
  obtain ⟨L, hL, q, _, hqOne, hMass⟩ := planar_entrance_mass_and_leakage n
  have hc : 0 < 1 - q := tsub_pos_of_lt hqOne
  refine ⟨L, hL, 1 - q, hc, tsub_le_self, ?_⟩
  intro D hD H hH hLower Q hQ hQpos A hA hContain
  have h := hMass hD hH hLower hQ hA 1 (by simpa only [pow_one] using hContain)
  exact ⟨ENNReal.mul_pos hQpos.ne' hc.ne', by simpa only [pow_one] using h.1⟩

end Harmonic
