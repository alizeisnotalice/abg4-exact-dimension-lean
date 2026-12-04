module

public import Harmonic.BrownianScaling
public import Harmonic.NestedExit
import Harmonic.EndpointMass
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Escape probabilities near exterior balls

The exterior ball has a positive chance of being hit before leaving the
comparison neighborhood. The normalized Wiener law makes this estimate
uniform over the position and scale of the original ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

public section

namespace Harmonic

noncomputable section

private def earlyBallExit (n : ℕ) (R : ℝ) : Set (Path (Ambient n)) :=
  {path | exitTime (ball 0 R) path ≤ (1 : ℝ≥0∞)}

private theorem measurableSet_earlyBallExit (n : ℕ) (R : ℝ) :
    MeasurableSet (earlyBallExit n R) :=
  (isClosed_exitTime_le isOpen_ball (1 : Time)).measurableSet

private theorem exists_small_earlyBallExit (n : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ euclideanWiener n 0 (earlyBallExit n R) < ε := by
  let S (k : ℕ) := earlyBallExit n ((k : ℝ) + 2)
  have hAnti : Antitone S := by
    intro k l hkl path hp
    have hkl' : (k : ℝ) + 2 ≤ (l : ℝ) + 2 := by
      gcongr
    exact (exitTime_mono_domain (ball_subset_ball hkl') path).trans hp
  have hEmpty : ⋂ k, S k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro path hpath
    have hBound : Bornology.IsBounded (path '' Icc 0 (1 : Time)) :=
      (isCompact_Icc.image path.continuous).isBounded
    obtain ⟨R, hR⟩ := hBound.subset_ball (0 : Ambient n)
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hHit : exitTime (ball (0 : Ambient n) ((k : ℝ) + 2)) path ≤ ((1 : Time) : ℝ≥0∞) := by
      simpa only [S, earlyBallExit, mem_ofPred_eq, ENNReal.coe_one] using mem_iInter.mp hpath k
    obtain ⟨t, ht, hOut⟩ := (exitTime_le_iff_exists isOpen_ball path 1).mp hHit
    exact hOut (ball_subset_ball (by linarith) (hR ⟨t, ⟨zero_le, ht⟩, rfl⟩))
  obtain ⟨k, hk⟩ := exists_measure_iInter_lt (μ := euclideanWiener n 0)
    (fun k ↦ (measurableSet_earlyBallExit n _).nullMeasurableSet) hε
    ⟨0, measure_ne_top _ _⟩ hEmpty
  have hInter : (⋂ l ≤ k, S l) = S k := by
    ext path
    simp only [mem_iInter]
    exact ⟨fun h ↦ h k le_rfl, fun h l hl ↦ hAnti hl h⟩
  rw [hInter] at hk
  exact ⟨(k : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) k], hk⟩

private theorem distance_rescale {n : ℕ} (r : Time)
    (p x y : Ambient n) :
    dist ((r : ℝ)⁻¹ • (x - p)) ((r : ℝ)⁻¹ • (y - p)) =
      (r : ℝ)⁻¹ * dist x y := by
  simp only [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (NNReal.zero_le_coe (q := r))]

private theorem normalizedPath_hits_exterior {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {x p z : Ambient n} {r : Time} (hr : r ≠ 0) {R a : ℝ}
    (hp : dist p x ≤ (r : ℝ)) (hz : ball z (a * (r : ℝ)) ⊆ Dᶜ)
    {path : Path (Ambient n)}
    (hEval : rescaleCenteredPath r p path 1 ∈ ball ((r : ℝ)⁻¹ • (z - p)) a)
    (hStay : rescaleCenteredPath r p path ∉ earlyBallExit n R) :
    exitPoint (D ∩ ball x ((R + 1) * (r : ℝ))) path ∉ D := by
  let U := D ∩ ball x ((R + 1) * (r : ℝ))
  have hU : IsOpen U := hD.inter isOpen_ball
  have hr' : 0 < (r : ℝ) := by exact_mod_cast pos_of_ne_zero hr
  have hOut : path (r ^ 2) ∉ D := by
    apply hz
    rw [mem_ball, rescaleCenteredPath_apply, mul_one, distance_rescale r p] at hEval
    exact mem_ball.mpr (by simpa only [mul_comm] using (inv_mul_lt_iff₀ hr').mp hEval)
  have ht : exitTime U path ≤ ((r ^ 2 : Time) : ℝ≥0∞) :=
    (exitTime_le_iff_exists hU path _).mpr ⟨r ^ 2, le_rfl, fun h ↦ hOut h.1⟩
  have hfinite : exitTime U path ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  let s : Time := (exitTime U path).toNNReal
  have hs : s ≤ r ^ 2 := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfinite]
    exact ht
  have hs' : s / r ^ 2 ≤ 1 := (div_le_iff₀ (pow_pos (pos_of_ne_zero hr) 2)).2 (by simpa using hs)
  have hStay' : ∀ v ≤ (1 : Time), rescaleCenteredPath r p path v ∈ ball (0 : Ambient n) R := by
    intro v hv
    by_contra hOutside
    apply hStay
    simpa only [earlyBallExit, mem_ofPred_eq, ENNReal.coe_one] using
      (exitTime_le_iff_exists isOpen_ball (rescaleCenteredPath r p path) 1).mpr ⟨v, hv, hOutside⟩
  have hNear : dist (path s) p < R * (r : ℝ) := by
    have hv := mem_ball.mp (hStay' _ hs')
    have hTime : r ^ 2 * (s / r ^ 2) = s := by
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hr)]
    rw [rescaleCenteredPath_apply, hTime, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr'), ← dist_eq_norm] at hv
    simpa only [mul_comm] using (inv_mul_lt_iff₀ hr').mp hv
  have hEnd : path s ∈ ball x ((R + 1) * (r : ℝ)) := by
    apply mem_ball.mpr
    calc
      dist (path s) x ≤ dist (path s) p + dist p x := dist_triangle _ _ _
      _ < R * (r : ℝ) + r := add_lt_add_of_lt_of_le hNear hp
      _ = (R + 1) * (r : ℝ) := by ring
  obtain ⟨v, hv, hOutside⟩ :=
    (exitTime_le_iff_exists hU path s).mp (by rw [ENNReal.coe_toNNReal hfinite])
  have hMin : s ≤ v := by
    have hle := (exitTime_le_iff_exists hU path v).mpr ⟨v, le_rfl, hOutside⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfinite]
    exact hle
  intro hInside
  exact hOutside (le_antisymm hv hMin ▸ ⟨hInside, hEnd⟩)

/-- A uniform loss of mass through the boundary before leaving a larger ball.
The exterior ball at scale `r` can have any center within distance `r` of
the anchor `x`. Both constants depend only on the dimension and aperture. -/
theorem exteriorBall_escape_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 1 < R ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c < 1 ∧
      ∀ {D : Set (Ambient n)} (_ : IsOpen D) {x p z : Ambient n} {r : Time},
        r ≠ 0 → dist p x ≤ (r : ℝ) → dist z x ≤ (r : ℝ) →
        ball z (a * (r : ℝ)) ⊆ Dᶜ →
        harmonicMeasure (D ∩ ball x ((R + 1) * (r : ℝ))) p D ≤ 1 - c := by
  let μ := euclideanWiener n 0
  obtain ⟨β, hβ, hUniform⟩ := compact_endpoint_mass (0 : Ambient n)
    (t := 1) one_ne_zero (closedBall 0 2) (isCompact_closedBall _ _) ha
  have hβOne : β ≤ 1 :=
    (hUniform 0 (mem_closedBall_self (by norm_num))).trans prob_le_one
  let c := β / 2
  have hc : 0 < c := ENNReal.div_pos hβ.ne' (by norm_num)
  have hcOne : c < 1 := by
    have h : c ≤ (1 : ℝ≥0∞) / 2 := by
      unfold c
      gcongr
    exact h.trans_lt (by norm_num)
  obtain ⟨R, hR, hSmall⟩ := exists_small_earlyBallExit n hc
  refine ⟨R, hR, c, hc, hcOne, ?_⟩
  intro D hD x p z r hr hp hz hExterior
  let center := (r : ℝ)⁻¹ • (z - p)
  let A := {path : Path (Ambient n) | path 1 ∈ ball center a}
  let B := earlyBallExit n R
  have hr' : 0 < (r : ℝ) := by exact_mod_cast pos_of_ne_zero hr
  have hCenter : center ∈ closedBall (0 : Ambient n) 2 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr'), ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr').2 (by linarith [dist_triangle z x p, dist_comm x p])
  have hA : β ≤ μ A := hUniform center hCenter
  have hB : μ B < c := hSmall
  have hSplit : μ A ≤ μ (A \ B) + μ B := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro path hpA
    by_cases hpB : path ∈ B
    · exact Or.inr hpB
    · exact Or.inl ⟨hpA, hpB⟩
  have hMass : c ≤ μ (A \ B) := by
    by_contra! h
    have hlt : μ (A \ B) + μ B < c + c := by
      calc
        _ < c + μ B := ENNReal.add_lt_add_right (measure_ne_top _ _) h
        _ ≤ c + c := by gcongr
    exact (not_lt_of_ge (hA.trans hSplit)) (hlt.trans_eq (ENNReal.add_halves β))
  let U := D ∩ ball x ((R + 1) * (r : ℝ))
  have hU : IsOpen U := hD.inter isOpen_ball
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have : IsProbabilityMeasure (harmonicMeasure U p) := harmonicMeasure_isProbabilityMeasure hn p hU hUb
  have hAB : MeasurableSet (A \ B) :=
    (isOpen_ball.measurableSet.preimage (ContinuousMap.measurable_eval 1)).diff
      (measurableSet_earlyBallExit n R)
  have hHit : c ≤ harmonicMeasure U p Dᶜ := by
    rw [harmonicMeasure_eq_firstExitLaw,
      firstExitLaw_eq_map_of_ae_finiteExit _ _ (euclideanWiener_ae_finiteExit hn p hUb),
      Measure.map_apply (measurable_exitPoint hU) hD.measurableSet.compl]
    calc
      c ≤ μ (A \ B) := hMass
      _ = euclideanWiener n p (rescaleCenteredPath r p ⁻¹' (A \ B)) := by
        change euclideanWiener n 0 (A \ B) = _
        rw [← map_rescaleCenteredPath_euclideanWiener r hr p,
          Measure.map_apply (measurable_rescaleCenteredPath r p) hAB]
      _ ≤ _ := measure_mono fun _ hpath ↦
        normalizedPath_hits_exterior hD hr hp hExterior hpath.1 hpath.2
  have hTotal : harmonicMeasure U p D + harmonicMeasure U p Dᶜ = 1 :=
    (measure_add_measure_compl hD.measurableSet).trans measure_univ
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_lt (hcOne.trans_le le_top)) ?_
  calc
    harmonicMeasure U p D + c ≤ harmonicMeasure U p D + harmonicMeasure U p Dᶜ := by gcongr
    _ = 1 := hTotal

private theorem bound_next_survival {n : ℕ} (hn : 0 < n) {U V D : Set (Ambient n)}
    (hU : IsOpen U) (hV : IsOpen V) (hD : IsOpen D) (hUV : U ⊆ V) (hVD : V ⊆ D)
    (hVb : Bornology.IsBounded V) {p : Ambient n} (hp : p ∈ U) (q : ℝ≥0∞)
    (hLocal : ∀ x ∈ frontier U, x ∈ D → harmonicMeasure V x D ≤ q) :
    harmonicMeasure V p D ≤ q * harmonicMeasure U p D := by
  rw [harmonicMeasure_nested_apply hn p hU hV hUV hVb hD.measurableSet]
  have hSupport : ∀ᵐ x ∂harmonicMeasure U p, x ∈ frontier U :=
    ae_iff.mpr (harmonicMeasure_frontier_compl hU hp)
  calc
    _ ≤ ∫⁻ x, D.indicator (fun _ ↦ q) x ∂harmonicMeasure U p := by
      apply lintegral_mono_ae
      filter_upwards [hSupport] with x hx
      by_cases hIn : x ∈ D
      · rw [indicator_of_mem hIn]
        exact hLocal x hx hIn
      · rw [indicator_of_notMem hIn, harmonicMeasure_of_notMem hV (fun hxV ↦ hIn (hVD hxV)),
          Measure.dirac_apply' _ hD.measurableSet, indicator_of_notMem hIn]
    _ = _ := by
      rw [lintegral_indicator hD.measurableSet, lintegral_const, Measure.restrict_apply_univ]

/-- The portion of a Brownian exit outside a closed ball is at most the
probability of first reaching the ball's boundary while still in the domain. -/
theorem harmonicMeasure_far_le_local_survival_of_ae_finite {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D)
    (hFin : ∀ y : Ambient n, ∀ᵐ w ∂euclideanWiener n y, exitTime D w ≠ ⊤)
    {x p : Ambient n} {r : ℝ}
    (hp : p ∈ D ∩ ball x r) :
    harmonicMeasure D p (closedBall x r)ᶜ ≤ harmonicMeasure (D ∩ ball x r) p D := by
  let U := D ∩ ball x r
  have hU : IsOpen U := hD.inter isOpen_ball
  have hS : MeasurableSet (closedBall x r)ᶜ := isClosed_closedBall.measurableSet.compl
  rw [harmonicMeasure_nested_apply_of_ae_finite p hU hD inter_subset_left hFin hS]
  have hSupport : ∀ᵐ y ∂harmonicMeasure U p, y ∈ frontier U :=
    ae_iff.mpr (harmonicMeasure_frontier_compl hU hp)
  calc
    _ ≤ ∫⁻ y, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂harmonicMeasure U p := by
      apply lintegral_mono_ae
      filter_upwards [hSupport] with y hy
      by_cases hIn : y ∈ D
      · rw [indicator_of_mem hIn]
        have : IsProbabilityMeasure (harmonicMeasure D y) :=
          firstExitLaw_isProbabilityMeasure hD _ (hFin y)
        exact prob_le_one
      · have hBall : y ∈ closedBall x r :=
          (isClosed_closedBall.closure_subset_iff.mpr (inter_subset_right.trans ball_subset_closedBall))
            (frontier_subset_closure hy)
        rw [indicator_of_notMem hIn, harmonicMeasure_of_notMem hD hIn,
          Measure.dirac_apply' _ hS, indicator_of_notMem (notMem_compl_iff.mpr hBall)]
    _ = _ := by
      rw [lintegral_indicator hD.measurableSet, lintegral_const, Measure.restrict_apply_univ, one_mul]

theorem harmonicMeasure_far_le_local_survival {n : ℕ} (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {x p : Ambient n} {r : ℝ}
    (hp : p ∈ D ∩ ball x r) :
    harmonicMeasure D p (closedBall x r)ᶜ ≤ harmonicMeasure (D ∩ ball x r) p D :=
  harmonicMeasure_far_le_local_survival_of_ae_finite hD
    (fun y ↦ euclideanWiener_ae_finiteExit hn y hDb) hp

/-- Exterior balls on `k` successive geometric scales give a geometric tail
for displacement of the actual first Brownian exit. -/
theorem exteriorBall_exit_displacement_of_ae_finite {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ {D : Set (Ambient n)} (_ : IsOpen D)
        (_ : ∀ y : Ambient n, ∀ᵐ w ∂euclideanWiener n y, exitTime D w ≠ ⊤)
        {x p : Ambient n} {r : ℝ} (_ : 0 < r) (_ : p ∈ D ∩ ball x r) (k : ℕ),
        (∀ j < k, ∃ z : Ambient n, dist z x ≤ r * L ^ j ∧ ball z (a * (r * L ^ j)) ⊆ Dᶜ) →
        harmonicMeasure D p (closedBall x (r * L ^ k))ᶜ ≤ q ^ k := by
  obtain ⟨R, hR, c, hc, hcOne, hStep⟩ := exteriorBall_escape_bound hn ha
  let L := R + 1
  let q := 1 - c
  have hL : 1 < L := by dsimp [L]; linarith
  have hLpos : 0 < L := zero_lt_one.trans hL
  refine ⟨L, hL, q, tsub_pos_of_lt hcOne,
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne', ?_⟩
  intro D hD hFin x p r hr hp k hHoles
  let window (j : ℕ) := D ∩ ball x (r * L ^ j)
  have hwOpen (j : ℕ) : IsOpen (window j) := hD.inter isOpen_ball
  have hwSub (j : ℕ) : window j ⊆ D := inter_subset_left
  have hwBound (j : ℕ) : Bornology.IsBounded (window j) := isBounded_ball.subset inter_subset_right
  have hrMono : Monotone (fun j : ℕ ↦ r * L ^ j) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL.le hij) hr.le
  have hwMono : Monotone window :=
    fun _ _ hij ↦ inter_subset_inter_right _ (ball_subset_ball (hrMono hij))
  have hwp (j : ℕ) : p ∈ window j := hwMono (Nat.zero_le j) (by simpa [window] using hp)
  have hSurvival (j : ℕ) (hj : j ≤ k) : harmonicMeasure (window j) p D ≤ q ^ j := by
    induction j with
    | zero =>
      have : IsProbabilityMeasure (harmonicMeasure (window 0) p) :=
        harmonicMeasure_isProbabilityMeasure hn p (hwOpen 0) (hwBound 0)
      simpa only [pow_zero] using prob_le_one (μ := harmonicMeasure (window 0) p) (s := D)
    | succ j ih =>
      obtain ⟨z, hz, hExterior⟩ := hHoles j (Nat.lt_of_succ_le hj)
      have hlocal : ∀ y ∈ frontier (window j), y ∈ D →
          harmonicMeasure (window (j + 1)) y D ≤ q := by
        intro y hy _
        let s : Time := ⟨r * L ^ j, (mul_pos hr (pow_pos hLpos j)).le⟩
        have hs : s ≠ 0 := by
          have hne : (s : ℝ) ≠ 0 := (mul_pos hr (pow_pos hLpos j)).ne'
          exact fun hzero ↦ hne (by simp only [hzero, NNReal.coe_zero])
        have hyClose : dist y x ≤ (s : ℝ) :=
          mem_closedBall.mp ((isClosed_closedBall.closure_subset_iff.mpr
            (inter_subset_right.trans ball_subset_closedBall)) (frontier_subset_closure hy))
        have hBound := hStep hD hs hyClose hz hExterior
        have hEq : r * L ^ (j + 1) = (R + 1) * (s : ℝ) := by
          change r * L ^ (j + 1) = (R + 1) * (r * L ^ j)
          rw [pow_succ]
          dsimp [L]
          ring
        simpa only [window, hEq] using hBound
      calc
        _ ≤ q * harmonicMeasure (window j) p D := bound_next_survival hn
          (hwOpen j) (hwOpen (j + 1)) hD (hwMono (Nat.le_succ j)) (hwSub (j + 1))
          (hwBound (j + 1)) (hwp j) q hlocal
        _ ≤ q * q ^ j := by gcongr; exact ih (Nat.le_of_succ_le hj)
        _ = q ^ (j + 1) := by rw [pow_succ']
  exact (harmonicMeasure_far_le_local_survival_of_ae_finite hD hFin (hwp k)).trans (hSurvival k le_rfl)

/-- Finite exits in the preceding result are automatic on a bounded domain. -/
theorem exteriorBall_exit_displacement {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ {D : Set (Ambient n)} (_ : IsOpen D) (_ : Bornology.IsBounded D)
        {x p : Ambient n} {r : ℝ} (_ : 0 < r) (_ : p ∈ D ∩ ball x r) (k : ℕ),
        (∀ j < k, ∃ z : Ambient n, dist z x ≤ r * L ^ j ∧ ball z (a * (r * L ^ j)) ⊆ Dᶜ) →
        harmonicMeasure D p (closedBall x (r * L ^ k))ᶜ ≤ q ^ k := by
  obtain ⟨L, hL, q, hq, hqOne, h⟩ := exteriorBall_exit_displacement_of_ae_finite hn ha
  exact ⟨L, hL, q, hq, hqOne, fun hD hDb ↦ h hD (fun y ↦ euclideanWiener_ae_finiteExit hn y hDb)⟩

end

end Harmonic
