module

public import ABG4.Cone

@[expose] public section
namespace ABG4.Cone

/-- A fluid point near the coarse epigraph and a boundary center near its graph
lie in one cone after a uniform vertical shift of its apex. -/
theorem translated_epigraph {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) {L δ z center : ℝ} (hL : 0 ≤ L)
    (x base y centerWitness : X)
    (lip : f centerWitness - f y ≤ L * dist centerWitness y)
    (he : f y ≤ z+δ) (hc : center ≤ f centerWitness+δ)
    (hxy : dist x y ≤ δ) (hbase : dist base centerWitness ≤ δ) :
    -L * dist base x ≤ z-(center-2*(1+L)*δ) := by
  have hd : dist centerWitness y ≤ δ+dist base x+δ := by
    calc
      _ ≤ dist centerWitness base + dist base y := dist_triangle _ _ _
      _ ≤ δ + (dist base x + dist x y) := by
        rw [dist_comm centerWitness base]
        linarith [dist_triangle base x y]
      _ ≤ _ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hL]

/-- Conversion from the vertical slope inequality to the angular coordinate
used by the polynomial, including points below the horizontal plane. -/
theorem angle_from_slope {z horizontal radius : ℝ} (_h : 0 ≤ horizontal)
    (hr : 0 < radius) (normSq : radius^2 = z^2+horizontal^2)
    (slope : -(13/16)*horizontal ≤ z) :
    0 ≤ (1-z/radius)/(41/25) ∧ (1-z/radius)/(41/25) ≤ 1 := by
  have hz : z ≤ radius := by nlinarith [sq_nonneg horizontal]
  have lower : -(16/25)*radius ≤ z := by
    by_cases hsign : 0 ≤ z
    · linarith
    · have hs := mul_nonneg (show 0 ≤ (13/16)*horizontal+z by linarith)
          (show 0 ≤ (13/16)*horizontal-z by linarith)
      by_contra! contra
      have ht := mul_pos (show 0 < -z-(16/25)*radius by linarith)
          (show 0 < -z+(16/25)*radius by linarith)
      nlinarith [sq_nonneg horizontal]
  constructor
  · apply div_nonneg _ (by norm_num)
    linarith [(div_le_one hr).2 hz]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<41/25)]
    linarith [(le_div_iff₀ hr).2 lower]

/-- R33 truncates after the whole width group. R36 uses the coarser
two-sided tail including the first uninstalled width. Both support 24 levels. -/
theorem translated_apex_budget :
    (4*(2/7)*128000 : ℚ) < 2^18 ∧
    (2*(1+13/16)*(8*2/7)*81920 : ℚ) < 2^20 ∧
    (2^20/2^102 : ℚ) < 1/8^24 := by norm_num

theorem shifted_radii {R d r : ℝ} (hR : 0 < R) (hd : d ≤ R/8^24)
    (hr : r ≤ R/8^24 + d) : 0 < R-d ∧ r/(R-d) ≤ 4/8^24 := by
  have hpos : 0 < R-d := by linarith
  exact ⟨hpos, (div_le_iff₀ hpos).2 (by linarith)⟩

/-- Exact one-shell charge from the polynomial's angular lower envelope. -/
theorem stopped_envelope_constant :
    (50000000/502807 : ℚ)*(2/8^12) = 390625/134971226324992 ∧
    (390625/134971226324992 : ℚ) < 1/2^28 := by norm_num

end ABG4.Cone
