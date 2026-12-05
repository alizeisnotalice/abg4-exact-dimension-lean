module

public import ABG4.PhysicalWordComparison

@[expose] public section

namespace ABG4

open Harmonic MeasureTheory Metric OrganizedSites PhysicalStage Set SixFaces
open scoped ENNReal Topology

local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSpace R.Address := ⊤
local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSingletonClass R.Address :=
  ⟨fun _ => trivial⟩
local instance {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance {count : ℕ → ℕ} : MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

private theorem window_subset_footprint {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (a : R.Address) : L.window a ⊆ openFootprintWindow := by
  rw [← physicalPrefixAperture_eq_window G a]
  exact inter_subset_right

private theorem window_measurable {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) : MeasurableSet (L.window a) :=
  ((L.numbered.site (R.index a)).placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet

/-- Every observed physical word has exactly the conditional planar exit
mass of its corresponding descendant aperture. -/
theorem physical_word_atom_eq_planar_aperture_ratio {count : ℕ → ℕ}
    {R : Rules count} {L : Layout R} {p : ℝ} {positive : CapProfile}
    (G : L.Geometry p positive) (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    (n k : ℕ) (z : Ambient 3) :
    (A.wordLaw (physicalRootProbability V) n k (A.atDepth n z)).real {A.word n k z} =
      (planarEntranceMeasure hU).real (L.window (A.atDepth (n+k) z)) /
        (planarEntranceMeasure hU).real (L.window (A.atDepth n z)) := by
  have hroot : horizontalRootMeasure V univ ≠ 0 := (horizontalRootMeasure_univ_pos hV hU).ne'
  have hEq (m : ℕ) : (horizontalRootMeasure V).real (A.cylinder m z) =
      (planarEntranceMeasure hU).real (L.window (A.atDepth m z)) := by
    have hWin := A.ae_cylinder_eq_window (physicalRootProbability V) G hcovered m z
    rw [physicalRootProbability_ae] at hWin
    rw [measureReal_congr hWin, measureReal_def, measureReal_def,
      horizontalRootMeasure_apply_eq_planarEntranceMeasure hV hU
        (window_measurable L _) (window_subset_footprint G _)]
  rw [A.wordLaw_observed_atom, conditionalWeight_physicalRootProbability hroot,
    conditionalWeight, hEq, hEq]

private theorem exists_observed_word_of_positive_atom {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} (A : PhysicalAddressCode L) (μ : Measure (Ambient 3)) (n k : ℕ)
    (a : R.Address) (w : Word count) (h : 0 < (A.wordLaw μ n k a).real {w}) :
    ∃ z, A.atDepth n z = a ∧ A.word n k z = w := by
  by_contra! hn
  have he : (A.word n k ⁻¹' {w} ∩ (A.atDepth n ⁻¹' {a})) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, ha⟩
    exact hn z ha hz
  rw [PhysicalAddressCode.wordLaw,
    map_measureReal_apply (A.measurable_word n k) (measurableSet_singleton _),
    normalizedPrefixMeasure, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply ((A.measurable_word n k) (measurableSet_singleton _)),
    he, measureReal_empty, mul_zero] at h
  exact lt_irrefl _ h

private theorem octadicScale_eq_exp (m : ℕ) :
    octadicScale m = Real.exp (-((m : ℝ) * Real.log 8)) := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  rfl

/-- Uniform doubling of the actual planar flux gives the one-letter
information envelope as soon as each child window contains a ball of
radius proportional to its width, centered on the true frontier. -/
theorem physical_child_information_envelope {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (A : PhysicalAddressCode L) {V : Set (Ambient 3)}
    (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {B c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hdoubling : ∀ x ∈ frontier (horizontalRoot V), ∀ r > 0,
      planarEntranceMeasure hU (ball x (2*r)) ≤
        ENNReal.ofReal B * planarEntranceMeasure hU (ball x r))
    (hcore : ∀ a : R.Address, ∃ x ∈ frontier (horizontalRoot V),
      ball x (c * octadicScale (level a.val)) ⊆ L.window a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n a w,
      0 < (A.wordLaw (physicalRootProbability V) n 1 a).real {w} →
      -Real.log ((A.wordLaw (physicalRootProbability V) n 1 a).real {w}) ≤
        M * (1 + PhysicalAddressCode.wordWidth 1 w) := by
  let α := Real.log B / Real.log 2
  let J := 3/c
  let C := B * J ^ α
  have hα : 0 ≤ α := div_nonneg (Real.log_nonneg hB) (Real.log_pos (by norm_num)).le
  have hJ : 1 ≤ J := (le_div_iff₀ hc).mpr (by linarith)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB
    (Real.one_le_rpow hJ hα)
  have hCpos := zero_lt_one.trans_le hC
  have hlogC := Real.log_nonneg hC
  refine ⟨Real.log C + α, add_nonneg hlogC hα, ?_⟩
  intro n a w hp
  obtain ⟨z, rfl, rfl⟩ := exists_observed_word_of_positive_atom A _ n 1 a w hp
  let a := A.atDepth n z
  let u := A.atDepth (n+1) z
  let s := octadicScale (level (A.word n 1 z))
  let width := octadicScale (level a.val)
  let flux := planarEntranceMeasure hU
  have hsu : octadicScale (level u.val) = width * s := by
    dsimp only [u, width, a, s]
    rw [← A.append_word n 1 z, level_append, octadicScale_add]
  have hs : 0 < s := octadicScale_pos _
  have hwidth : 0 < width := octadicScale_pos _
  have hwNonneg : 0 ≤ PhysicalAddressCode.wordWidth 1 (A.word n 1 z) := by
    unfold PhysicalAddressCode.wordWidth
    positivity
  have hsExp : s = Real.exp (-PhysicalAddressCode.wordWidth 1 (A.word n 1 z)) := by
    simpa only [PhysicalAddressCode.wordWidth, Nat.cast_one, div_one] using
      octadicScale_eq_exp (level (A.word n 1 z))
  have hs₁ : s ≤ 1 := by rw [hsExp, Real.exp_le_one_iff]; exact neg_nonpos.mpr hwNonneg
  have hratio := physical_word_atom_eq_planar_aperture_ratio G A hV hU hcovered n 1 z
  change _ = flux.real (L.window u) / flux.real (L.window a) at hratio
  have hFreal : 0 < flux.real (L.window a) := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    intro e
    rw [hratio, ← e, div_zero] at hp
    exact lt_irrefl _ hp
  have hFpos : 0 < flux (L.window a) := ENNReal.toReal_pos_iff.mp hFreal |>.1
  have hFfin : flux (L.window a) ≠ ∞ := ENNReal.toReal_pos_iff.mp hFreal |>.2.ne
  have hnest : L.window u ⊆ L.window a := G.windows.nested_of_prefix
    (A.nested (Nat.le_succ n) z)
  obtain ⟨x, hx, hsmall⟩ := hcore u
  have hxU : x ∈ L.window u := hsmall (mem_ball_self (mul_pos hc (octadicScale_pos _)))
  have hLarge : L.window a ⊆ ball x (J * (c*width)) := by
    intro y hy
    have hdist := physical_dist_le_of_mem_siteWindow _ hy (hnest hxU)
    rw [(L.site_metrics a).1] at hdist
    apply mem_ball.mpr
    calc
      dist y x ≤ 2*width := hdist
      _ < 3*width := by linarith
      _ = J*(c*width) := by dsimp [J]; field_simp
  have hSmall : ball x (s*(c*width)) ⊆ L.window u := by
    rw [show s*(c*width) = c*octadicScale (level u.val) by rw [hsu]; ring]
    exact hsmall
  have hr := localBallMassFraction_lower_bound hLarge hFpos hFfin
    (congrArg flux (inter_eq_left.mpr (hSmall.trans hnest)))
    (hdoubling x hx) hJ hB hs hs₁ (mul_pos hc hwidth)
  have hlower : C⁻¹ * s^α ≤ (A.wordLaw (physicalRootProbability V) n 1 a).real {A.word n 1 z} := by
    rw [hratio]
    refine hr.trans (div_le_div_of_nonneg_right (measureReal_mono hSmall ?_) hFreal.le)
    exact measure_ne_top_of_subset hnest hFfin
  have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hCpos) (Real.rpow_pos_of_pos hs _))
    hlower
  rw [Real.log_mul (inv_ne_zero hCpos.ne') (Real.rpow_pos_of_pos hs _).ne',
    Real.log_inv, Real.log_rpow hs, hsExp, Real.log_exp] at hlog
  calc
    -Real.log _ ≤ Real.log C + α*PhysicalAddressCode.wordWidth 1 (A.word n 1 z) := by linarith
    _ ≤ (Real.log C + α) * (1 + PhysicalAddressCode.wordWidth 1 (A.word n 1 z)) := by
      nlinarith [mul_nonneg hlogC hwNonneg]

end ABG4
