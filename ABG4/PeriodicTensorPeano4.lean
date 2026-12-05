module

public import ABG4.PeriodicPeano4
public import ABG4.PeriodicGenerator

@[expose] public section
namespace ABG4.PeriodicTensorPeano4
open Set Finset MeasureTheory intervalIntegral ABG4.Periodic
open scoped BigOperators ContDiff Interval

noncomputable def cut (a : ℝ) (i : ℕ) : ℝ := 2*a*i

noncomputable def middle (a : ℝ) (i : ℕ) : ℝ := cut a i+a

noncomputable def tile (a : ℝ) (i : ℕ) : Set ℝ := Icc (cut a i) (cut a (i+1))

private theorem cut_succ (a : ℝ) (i : ℕ) : cut a (i+1) = cut a i+2*a := by
  simp [cut]
  ring

private theorem tile_mid {a : ℝ} (ha : 0 < a) (i : ℕ) : middle a i ∈ tile a i := by
  rw [tile, middle, cut_succ]
  exact ⟨by linarith, by linarith⟩

private theorem interval_sum {a : ℝ} {f : ℝ → ℝ} (h : Continuous f) (n : ℕ) :
    (∑ j ∈ range n, ∫ y in cut a j..cut a (j+1), f y) =
      ∫ y in 0..cut a n, f y := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [sum_range_succ, ih, integral_add_adjacent_intervals
      (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

private theorem continuous_integral_x {a : ℝ} {n : ℕ} (ha : 0 < a)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun q : Phase => f q.1 q.2)) :
    Continuous (fun y => ∫ x in 0..cut a n, f x y) := by
  have hab : 0 ≤ cut a n := by unfold cut; positivity
  have h : Continuous (Function.uncurry (fun y x => f x y)) :=
    hf.comp (by fun_prop : Continuous (fun q : Phase => (q.2,q.1)))
  simpa only [integral_of_le hab, integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
      (f := fun y x => f x y) h (isCompact_Icc (a := 0) (b := cut a n)))

/-- A periodic midpoint bound on a square from cellwise pure fourth partial
derivatives. The normalization is one cell side per integral. -/
theorem tensor_upper {a : ℝ} (ha : 0 < a) {n : ℕ}
    {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 4 (fun q : Phase => f q.1 q.2))
    (perX : ∀ y, deriv (fun x => f x y) (cut a n) = deriv (fun x => f x y) 0)
    (perY : ∀ i < n, deriv (f (middle a i)) (cut a n) = deriv (f (middle a i)) 0)
    (Mx My : ℕ → ℕ → ℝ)
    (hx : ∀ i < n, ∀ j < n, ∀ x ∈ tile a i, ∀ y ∈ tile a j,
      |iteratedDeriv 4 (fun t => f t y) x| ≤ Mx i j)
    (hy : ∀ i < n, ∀ j < n, ∀ y ∈ tile a j,
      |iteratedDeriv 4 (f (middle a i)) y| ≤ My i j) :
    (∫ y in 0..cut a n, (∫ x in 0..cut a n, f x y)/(2*a))/(2*a) ≤
      (∑ i ∈ range n, ∑ j ∈ range n, f (middle a i) (middle a j)) +
      (7*a^4/360) * (∑ i ∈ range n, ∑ j ∈ range n, (Mx i j + My i j)) := by
  let wx y := (∫ x in 0..cut a n, f x y)/(2*a)
  let mx y := ∑ i ∈ range n, f (middle a i) y
  let K := 7*a^4/360
  have side : 0 < 2*a := by positivity
  have Cx : Continuous wx := (continuous_integral_x ha hf.continuous).div_const _
  have Cy (i : ℕ) : Continuous (f (middle a i)) := by
    exact hf.continuous.comp (by fun_prop : Continuous (fun y : ℝ => (middle a i,y)))
  have Cs : Continuous mx := continuous_finsetSum _ (fun i _ => Cy i)
  have smallX (j : ℕ) (hj : j < n) (y : ℝ) (hY : y ∈ tile a j) :
      wx y-mx y ≤ K*(∑ i ∈ range n, Mx i j) := by
    have hfx : ContDiff ℝ 4 (fun x => f x y) :=
      hf.comp (by fun_prop : ContDiff ℝ 4 (fun x : ℝ => (x,y)))
    have H := ABG4.periodicMidpointAbs ha (b := 0) hfx
      (by simpa only [zero_add, cut] using perX y) (fun i => Mx i j)
      (fun i hi x hX => hx i hi j hj x (by simpa only [tile, cut, zero_add] using hX) y hY)
    simpa only [zero_add, wx, mx, middle, cut, K] using (abs_le.mp H).2
  have xIntegral (j : ℕ) (hj : j < n) :
      (∫ y in cut a j..cut a (j+1), wx y-mx y) ≤ (2*a)*(K*(∑ i ∈ range n, Mx i j)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (show cut a j ≤ cut a (j+1) by rw [cut_succ]; linarith)
      ((Cx.sub Cs).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      (fun y hY => smallX j hj y hY)
    change (∫ y in cut a j..cut a (j+1), (wx-mx) y) ≤ _
    simpa only [intervalIntegral.integral_const, smul_eq_mul, cut_succ,
      add_sub_cancel_left] using hmono
  have xBound : (∫ y in 0..cut a n, wx y)/(2*a) ≤
      (∫ y in 0..cut a n, mx y)/(2*a) + K*(∑ i ∈ range n, ∑ j ∈ range n, Mx i j) := by
    have sumX := sum_le_sum fun j hj => xIntegral j (mem_range.mp hj)
    change (∑ j ∈ range n, ∫ y in cut a j..cut a (j+1), (wx-mx) y) ≤ _ at sumX
    rw [interval_sum (Cx.sub Cs)] at sumX
    change (∫ y in 0..cut a n, wx y-mx y) ≤ _ at sumX
    rw [integral_sub (Cx.intervalIntegrable _ _) (Cs.intervalIntegrable _ _),
      ← mul_sum, ← mul_sum, sum_comm (s := range n) (t := range n)] at sumX
    apply (div_le_iff₀ side).2
    have hcancel : ((∫ y in 0..cut a n, mx y)/(2*a))*(2*a) =
        (∫ y in 0..cut a n, mx y) := div_mul_cancel₀ _ side.ne'
    rw [add_mul, hcancel]
    linarith only [sumX]
  have smallY (i : ℕ) (hi : i < n) :
      (∫ y in 0..cut a n, f (middle a i) y)/(2*a) ≤
      (∑ j ∈ range n, f (middle a i) (middle a j)) + K*(∑ j ∈ range n, My i j) := by
    have hfy : ContDiff ℝ 4 (f (middle a i)) :=
      hf.comp (by fun_prop : ContDiff ℝ 4 (fun y : ℝ => (middle a i,y)))
    have H := ABG4.periodicMidpointAbs ha (b := 0) hfy
      (by simpa only [zero_add, cut] using perY i hi) (My i)
      (fun j hj y hY => hy i hi j hj y (by simpa only [tile, cut, zero_add] using hY))
    simpa only [zero_add, cut, middle, K, add_comm] using sub_le_iff_le_add.mp (abs_le.mp H).2
  have yBound : (∫ y in 0..cut a n, mx y)/(2*a) ≤
      (∑ i ∈ range n, ∑ j ∈ range n, f (middle a i) (middle a j)) +
      K*(∑ i ∈ range n, ∑ j ∈ range n, My i j) := by
    unfold mx
    rw [integral_finsetSum (fun i _ => (Cy i).intervalIntegrable _ _), Finset.sum_div]
    simpa only [sum_add_distrib, ← mul_sum] using
      (sum_le_sum fun i hi => smallY i (mem_range.mp hi))
  have last := xBound.trans (add_le_add_left yBound _)
  simpa only [wx, K, sum_add_distrib, mul_add, add_assoc, add_left_comm, add_comm] using last

end ABG4.PeriodicTensorPeano4
