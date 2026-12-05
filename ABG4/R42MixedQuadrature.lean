module

public import ABG4.R42FourthQuadrature

@[expose] public section
namespace ABG4.R42MixedQuadrature

open Set Finset MeasureTheory intervalIntegral ABG4.Periodic ABG4.PeriodicTensorPeano4
  ABG4.R42FourthQuadrature
open scoped BigOperators ContDiff Interval

theorem tile_subset_parent (i : ℕ) : tile radius i ⊆ tile (2 * radius) (i/2) := by
  have h₀ : (2 : ℝ) * ((i/2 : ℕ) : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast (show 2*(i/2) ≤ i by omega)
  have h₁ : (i + 1 : ℕ) ≤ 2*(i/2+1) := by omega
  have h₁' : ((i + 1 : ℕ) : ℝ) ≤ 2 * ((i/2+1 : ℕ) : ℝ) := by exact_mod_cast h₁
  unfold tile cut
  refine Set.Icc_subset_Icc ?_ ?_
  · convert mul_le_mul_of_nonneg_left h₀ (by linarith [radius_pos] : 0 ≤ 2*radius) using 1
    ring
  · convert mul_le_mul_of_nonneg_left h₁' (by linarith [radius_pos] : 0 ≤ 2*radius) using 1
    ring

private theorem sum_pairs {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ i ∈ range (2*n), f (i/2)) = (∑ i ∈ range n, (f i + f i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : 2 * (n+1) = (2*n+1)+1 := by omega
    have h₁ : (2*n+1)/2 = n := by omega
    have h₂ : (2*n)/2 = n := by omega
    rw [h₀, sum_range_succ, sum_range_succ, h₁, h₂, ih, sum_range_succ, add_assoc]

theorem sum_parent (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, f (i/2) (j/2)) =
      4 * (∑ i ∈ range 128, ∑ j ∈ range 128, f i j) := by
  change (∑ i ∈ range (2*128), ∑ j ∈ range (2*128), f (i/2) (j/2)) = _
  rw [sum_pairs (fun i => ∑ j ∈ range (2*128), f i (j/2)) 128]
  have hrow (i : ℕ) : (∑ j ∈ range (2*128), f i (j/2)) =
      2 * (∑ j ∈ range 128, f i j) := by
    rw [sum_pairs (f i) 128]
    simp only [← two_mul, ← mul_sum]
  simp only [hrow, ← two_mul, ← mul_sum]
  ring

private theorem deriv_period_end {f : ℝ → ℝ} {P : ℝ}
    (hp : ∀ x, f (x+P) = f x) : deriv f P = deriv f 0 := by
  have hfun : (fun x => f (x+P)) = f := funext hp
  have h := deriv_comp_add_const f P 0
  rw [hfun, zero_add] at h
  exact h.symm

/-- Apply the fine periodic quadrature formula using pure fourth-derivative
bounds from parent tiles of twice the side length. -/
theorem entropy_of_parent_fourth_boxes {T : Phase → ℝ}
    (hT : ContDiff ℝ 4 T) (hp : ∀ q, 0 < vertical q (T q))
    (hper : ∀ (q : Phase) (i j : ℤ),
      T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = T q)
    (Mx My : ℕ → ℕ → ℝ)
    (hfour : ∀ i < 128, ∀ j < 128, ∀ x ∈ tile (2*radius) i, ∀ y ∈ tile (2*radius) j,
      |iteratedDeriv 4 (fun t => H T (t,y)) x| ≤ Mx i j ∧
      |iteratedDeriv 4 (fun t => H T (x,t)) y| ≤ My i j)
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7)
    (hM : (∑ i ∈ range 128, ∑ j ∈ range 128, (Mx i j+My i j)) / (128:ℝ)^2 ≤ 2500) :
    periodMean T < -(3549/1000000 : ℝ) := by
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
  have e : 7*radius^4/360 * 2500 ≤ 7*((22/7)/256 : ℝ)^4/360 * 2500 := by
    gcongr
    exact radius_pos.le
  have herror := (mul_le_mul_of_nonneg_left hM (show 0 ≤ 7*radius^4/360 by positivity)).trans e
  exact (hscaled.trans (add_le_add hm herror)).trans_lt (by norm_num)

end ABG4.R42MixedQuadrature
