module

public import ABG4.R42MixedQuadrature

@[expose] public section
namespace ABG4.R42QuarterParent

open Set Finset MeasureTheory intervalIntegral ABG4.Periodic ABG4.PeriodicTensorPeano4
  ABG4.R42FourthQuadrature ABG4.R42MixedQuadrature
open scoped BigOperators ContDiff Interval

private theorem deriv_period_end {f : ℝ → ℝ} {P : ℝ}
    (hp : ∀ x, f (x+P) = f x) : deriv f P = deriv f 0 := by
  have hfun : (fun x => f (x+P)) = f := funext hp
  have h := deriv_comp_add_const f P 0
  rw [hfun, zero_add] at h
  exact h.symm

/-- Exact quadrature error coefficient for any nonnegative parent fourth mean. -/
theorem periodMean_le_with_parent_fourth_mean {T : Phase → ℝ}
    (hT : ContDiff ℝ 4 T) (hp : ∀ q, 0 < vertical q (T q))
    (hper : ∀ (q : Phase) (i j : ℤ),
      T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = T q)
    (Mx My : ℕ → ℕ → ℝ)
    (hfour : ∀ i < 128, ∀ j < 128, ∀ x ∈ tile (2*radius) i, ∀ y ∈ tile (2*radius) j,
      |iteratedDeriv 4 (fun t => H T (t,y)) x| ≤ Mx i j ∧
      |iteratedDeriv 4 (fun t => H T (x,t)) y| ≤ My i j)
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7)
    {B : ℝ} (hB : 0 ≤ B)
    (hM : (∑ i ∈ range 128, ∑ j ∈ range 128, (Mx i j+My i j)) / (128:ℝ)^2 ≤ B) :
    periodMean T ≤ (-35503 : ℝ)/10^7 + (14641/33146410106880 : ℝ)*B := by
  have hfx (y : ℝ) :
      deriv (fun x => H T (x,y)) (cut radius 256) = deriv (fun x => H T (x,y)) 0 := by
    rw [full_period]
    apply deriv_period_end
    intro x
    simpa using density_translate hper (x,y) 1 0
  have hfy (i : ℕ) :
      deriv (fun y => H T (middle radius i,y)) (cut radius 256) =
        deriv (fun y => H T (middle radius i,y)) 0 := by
    rw [full_period]
    apply deriv_period_end
    intro y
    simpa using density_translate hper (middle radius i,y) 0 1
  have tileMid (i : ℕ) : middle radius i ∈ tile radius i := by
    unfold middle tile cut
    push_cast
    constructor <;> linarith [radius_pos]
  have h := tensor_upper radius_pos (density_smooth_four hT hp) hfx (fun i _ => hfy i)
    (fun i j => Mx (i/2) (j/2)) (fun i j => My (i/2) (j/2))
    (fun i hi j hj x hx y hy => (hfour (i/2) (by omega) (j/2) (by omega)
      x (tile_subset_parent i hx) y (tile_subset_parent j hy)).1)
    (fun i hi j hj y hy => (hfour (i/2) (by omega) (j/2) (by omega)
      (middle radius i) (tile_subset_parent i (tileMid i)) y (tile_subset_parent j hy)).2)
  rw [sum_parent (fun i j => Mx i j+My i j)] at h
  have hscaled := div_le_div_of_nonneg_right h (show 0 ≤ (256 : ℝ)^2 by positivity)
  rw [full_period, intervalIntegral.integral_div] at hscaled
  have scale : (2*radius)*((2*radius)*(256:ℝ)^2) = (2*Real.pi)^2 := by unfold radius; ring
  rw [div_div, div_div, scale, add_div] at hscaled
  replace hscaled : periodMean T ≤ _ := hscaled
  have norm_parent (S : ℝ) : (4*S)/(256:ℝ)^2 = S/(128:ℝ)^2 := by ring
  rw [mul_div_assoc, norm_parent] at hscaled
  have hr : radius ≤ ((22/7)/256 : ℝ) := by
    unfold radius
    gcongr
    linarith only [Real.pi_lt_d20]
  have e : 7*radius^4/360 * B ≤ 7*((22/7)/256 : ℝ)^4/360 * B := by
    gcongr
    exact radius_pos.le
  have herror := (mul_le_mul_of_nonneg_left hM (show 0 ≤ 7*radius^4/360 by positivity)).trans e
  have coeff : 7*((22/7)/256 : ℝ)^4/360 = 14641/33146410106880 := by norm_num
  rw [coeff] at herror
  exact hscaled.trans (add_le_add hm herror)

/-- The 2900 parent budget retains the unchanged signed rate. -/
theorem quarter_parent_2900_margin :
    (-35503 : ℝ)/10^7 + (14641/33146410106880 : ℝ)*2900 <
      -(3549/1000000 : ℝ) := by norm_num

#print axioms periodMean_le_with_parent_fourth_mean
#print axioms quarter_parent_2900_margin

end ABG4.R42QuarterParent
