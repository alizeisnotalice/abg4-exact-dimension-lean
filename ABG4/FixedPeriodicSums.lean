module

public import ABG4.DyadicInterval
public import ABG4.PeriodicGenerator

@[expose] public section
namespace ABG4.FixedPeriodicSums
open ABG4.DyadicInterval ABG4.Periodic
open scoped BigOperators ContDiff

/-- Each accepted contiguous block carries an integer upper bound on its sum
at the common binary scale. -/
def Upper (p : ℕ) (F : ℕ → ℝ) (first count : ℕ) (hi : ℤ) : Prop :=
  (∑ k ∈ Finset.range count, F (first+k)) * (denom p : ℝ) ≤ (hi : ℝ)

theorem upper_entry {p : ℕ} {F : ℕ → ℝ} {i : ℕ} {hi : ℤ}
    (h : F i * (denom p : ℝ) ≤ (hi : ℝ)) : Upper p F i 1 hi := by
  simpa [Upper] using h

theorem upper_append {p : ℕ} {F : ℕ → ℝ} {first count₀ count₁ : ℕ} {hi₀ hi₁ : ℤ}
    (h₀ : Upper p F first count₀ hi₀)
    (h₁ : Upper p F (first+count₀) count₁ hi₁) :
    Upper p F first (count₀+count₁) (hi₀+hi₁) := by
  unfold Upper at *
  rw [Finset.sum_range_add, add_mul, Int.cast_add]
  simpa only [Nat.add_assoc] using add_le_add h₀ h₁

theorem upper_of_entries {p : ℕ} {F : ℕ → ℝ} {f : ℕ → ℤ} {first count : ℕ}
    (h : ∀ k < count, F (first+k) * (denom p : ℝ) ≤ (f k : ℝ)) :
    Upper p F first count (∑ k ∈ Finset.range count, f k) := by
  rw [Upper, Finset.sum_mul, Int.cast_sum]
  exact Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)

theorem upper_grid_from_rows {p : ℕ} {F : ℕ → ℕ → ℝ} {hi : ℕ → ℤ}
    (h : ∀ i < 1024, Upper p (F i) 0 1024 (hi i)) :
    Upper p (fun i => ∑ j ∈ Finset.range 1024, F i j) 0 1024
      (∑ i ∈ Finset.range 1024, hi i) := by
  apply upper_of_entries
  intro i hi'
  simpa only [Upper, zero_add] using h i hi'

theorem upper_grid_mean {p : ℕ} {F : ℕ → ℕ → ℝ} {hi : ℤ} {limit : ℝ}
    (h : Upper p (fun i => ∑ j ∈ Finset.range 1024, F i j) 0 1024 hi)
    (budget : (hi : ℝ) ≤ limit * (1024 : ℝ)^2 * (denom p : ℝ)) :
    (∑ i ∈ Finset.range 1024, ∑ j ∈ Finset.range 1024, F i j)/(1024:ℝ)^2 ≤ limit := by
  apply (div_le_iff₀ (by positivity : 0 < (1024:ℝ)^2)).2
  apply (mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp
  exact (by simpa only [Upper, zero_add] using h : _ ≤ (hi : ℝ)).trans budget

/-- Integer row sums supply both aggregate inputs of the R42 quadrature
theorem. The actual derivative guards are still checked on their real cells. -/
theorem entropy_from_integer_rows {p : ℕ} {T : Phase → ℝ}
    (hT : ContDiff ℝ 2 T) (hpos : ∀ q, 0 < vertical q (T q)) (Mx My : ℕ → ℕ → ℝ)
    (hxx : ∀ i < 1024, ∀ j < 1024, ∀ y ∈ Set.Icc (-halfWidth) halfWidth,
      ∀ x ∈ Set.Icc (-halfWidth) halfWidth,
        iteratedDeriv 2 (centeredDensity T (gridCenter i j) y) x ≤ Mx i j)
    (hyy : ∀ i < 1024, ∀ j < 1024, ∀ y ∈ Set.Icc (-halfWidth) halfWidth,
        iteratedDeriv 2 (fun u => centeredDensity T (gridCenter i j) u 0) y ≤ My i j)
    (mid : ℕ → ℤ)
    (hMid : ∀ i < 1024, Upper p (fun j => H T (gridCenter i j)) 0 1024 (mid i))
    (bMid : (↑(∑ i ∈ Finset.range 1024, mid i) : ℝ) ≤
      (ABG4.Certificate.midpointUpper : ℝ) * (1024 : ℝ)^2 * (denom p : ℝ))
    (err : ℕ → ℤ)
    (hErr : ∀ i < 1024, Upper p (fun j => (Mx i j+My i j)*halfWidth^2/6) 0 1024 (err i))
    (bErr : (↑(∑ i ∈ Finset.range 1024, err i) : ℝ) ≤
      (ABG4.Certificate.quadratureError : ℝ) * (1024 : ℝ)^2 * (denom p : ℝ)) :
    periodMean T < -(3549/1000000 : ℝ) := by
  exact entropy_of_cell_bounds hT hpos Mx My hxx hyy
    (upper_grid_mean (upper_grid_from_rows hMid) bMid)
    (upper_grid_mean (upper_grid_from_rows hErr) bErr)

end ABG4.FixedPeriodicSums
