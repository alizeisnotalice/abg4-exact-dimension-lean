module

public import ABG4.CartesianCone
public import Harmonic.EuclideanWiener
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace ABG4.Cone
open Filter Set MeasureTheory Harmonic
open scoped ENNReal

/-- Radius and vertical component measured from a fixed apex. -/
noncomputable def polarAngle (apex y : Ambient 3) : ℝ :=
  (1-(y-apex).ofLp 2 / dist y apex)/(41/25)

noncomputable def physicalBarrier (apex y : Ambient 3) : ℝ :=
  √(dist y apex) * q (polarAngle apex y)

private theorem dist_squared (apex y : Ambient 3) :
    dist y apex ^ 2 = (y-apex).ofLp 0 ^ 2 + (y-apex).ofLp 1 ^ 2 + (y-apex).ofLp 2 ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem physicalBarrier_eq_cartesian (apex y : Ambient 3) :
    physicalBarrier apex y =
      cartesianBarrier ((y-apex).ofLp 0) ((y-apex).ofLp 1) ((y-apex).ofLp 2) := by
  rw [physicalBarrier, cartesianBarrier, ← dist_squared, Real.sqrt_sq dist_nonneg]
  congr 2
  unfold polarAngle
  ring

/-- The supermean inequality for this one function suffices to bound the true
finite-pole Brownian mass of escaping the shell. -/
theorem exit_charge_of_supermean {D : Set (Ambient 3)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (apex pole : Ambient 3)
    (R : ℝ) (hR : 0 < R)
    (hstart : dist pole apex / R ≤ 4/8^24)
    (startAngle : polarAngle apex pole ∈ Icc (0:ℝ) 1)
    (exitAngle : ∀ᵐ y ∂harmonicMeasure D pole, polarAngle apex y ∈ Icc (0:ℝ) 1)
    (hint : Integrable (physicalBarrier apex) (harmonicMeasure D pole))
    (supermean : ∫ y, physicalBarrier apex y ∂harmonicMeasure D pole ≤ physicalBarrier apex pole) :
    (harmonicMeasure D pole).real {y | R ≤ dist y apex} ≤ 390625/134971226324992 := by
  let μ := harmonicMeasure D pole
  let outer := {y | R ≤ dist y apex}
  have hOuter : MeasurableSet outer := isClosed_le continuous_const (continuous_id.dist continuous_const) |>.measurableSet
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) pole hD hb
  let m : ℝ := 502807/50000000
  have hm : 0 < m := by norm_num [m]
  have hS : 0 < √R := Real.sqrt_pos.2 hR
  have leF : outer.indicator (fun _ => m*√R) ≤ᵐ[μ] physicalBarrier apex := by
    filter_upwards [exitAngle] with y hy
    have low := (angular_range hy.1 hy.2).1
    change outer.indicator _ y ≤ √(dist y apex)*q (polarAngle apex y)
    by_cases h : y ∈ outer
    · rw [indicator_of_mem h, mul_comm (√_)]
      exact mul_le_mul low (Real.sqrt_le_sqrt h) hS.le (hm.le.trans low)
    · rw [indicator_of_notMem h]
      exact mul_nonneg (Real.sqrt_nonneg _) (hm.le.trans low)
  have bound := (integral_mono_ae ((integrable_const (μ := μ) (m*√R)).indicator hOuter) hint leF).trans supermean
  rw [integral_indicator_const _ hOuter, smul_eq_mul] at bound
  have high := mul_le_mul_of_nonneg_left (angular_range startAngle.1 startAngle.2).2
      (Real.sqrt_nonneg (dist pole apex))
  change μ.real outer*(m*√R) ≤ √(dist pole apex)*q (polarAngle apex pole) at bound
  have hDist : dist pole apex ≤ (4/8^24)*R := (div_le_iff₀ hR).mp hstart
  have hsqrt := Real.sqrt_le_sqrt hDist
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4/8^24)] at hsqrt
  have hNum : √(4/8^24:ℝ) = 2/8^12 := by norm_num
  rw [hNum] at hsqrt
  have fin : μ.real outer*m ≤ 2/8^12 :=
    (mul_le_mul_iff_left₀ hS).mp (by
      rw [mul_assoc]
      rw [mul_one] at high
      exact bound.trans (high.trans hsqrt))
  dsimp [m] at fin
  change μ.real outer ≤ _
  linarith only [fin]

/-- Closed angular inequalities allow direct use of full frontier support. -/
def coneSector (apex : Ambient 3) : Set (Ambient 3) :=
  {y | -(16/25)*dist y apex ≤ (y-apex).ofLp 2 ∧ (y-apex).ofLp 2 ≤ dist y apex}

theorem coneSector_closed (apex : Ambient 3) : IsClosed (coneSector apex) := by
  have Z : Continuous (fun y : Ambient 3 => (y-apex).ofLp 2) := by fun_prop
  have R : Continuous (fun y : Ambient 3 => dist y apex) := by fun_prop
  exact (isClosed_le (continuous_const.mul R) Z).inter (isClosed_le Z R)

theorem angle_in_sector {y apex : Ambient 3} (h : y ∈ coneSector apex) :
    polarAngle apex y ∈ Icc (0:ℝ) 1 := by
  unfold polarAngle
  by_cases e : y = apex
  · subst y
    norm_num
  have pos := dist_pos.mpr e
  have upper := (div_le_one pos).2 h.2
  have lower := (le_div_iff₀ pos).2 h.1
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<41/25)]
    linarith

/-- For an actual bounded domain in the indicated angular sector, the only
analytic input is the Brownian supermean of the explicit Cartesian barrier. -/
theorem exit_charge_in_cone {D : Set (Ambient 3)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (apex pole : Ambient 3) (hp : pole ∈ D)
    (sector : D ⊆ coneSector apex) (R : ℝ) (hR : 0 < R)
    (hstart : dist pole apex / R ≤ 4/8^24)
    (supermean : ∫ y, physicalBarrier apex y ∂harmonicMeasure D pole ≤ physicalBarrier apex pole) :
    (harmonicMeasure D pole).real {y | R ≤ dist y apex} ≤ 390625/134971226324992 := by
  let μ := harmonicMeasure D pole
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) pole hD hb
  have hFront : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)
  have hClose : ∀ᵐ y ∂μ, y ∈ closure D := hFront.mono fun _ h => frontier_subset_closure h
  have hA : ∀ᵐ y ∂μ, polarAngle apex y ∈ Icc (0:ℝ) 1 :=
    hClose.mono fun _ h => angle_in_sector ((coneSector_closed apex).closure_subset_iff.2 sector h)
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall apex).1 hb.closure
  have hMeas : Measurable (physicalBarrier apex) := by
    unfold physicalBarrier polarAngle q
    fun_prop
  have hI : Integrable (physicalBarrier apex) μ := by
    apply (integrable_const (μ := μ) (√M)).mono' hMeas.aestronglyMeasurable
    filter_upwards [hA, hClose] with y ha hy
    obtain ⟨l,u⟩ := angular_range ha.1 ha.2
    have q0 : 0 ≤ q (polarAngle apex y) := by linarith
    rw [Real.norm_eq_abs, physicalBarrier, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) q0)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) u).trans (Real.sqrt_le_sqrt (hM hy))
  exact exit_charge_of_supermean hD hb apex pole R hR hstart (angle_in_sector (sector hp)) hA hI supermean

end ABG4.Cone
