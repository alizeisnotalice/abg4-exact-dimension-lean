module

public import Harmonic.CorkscrewEscape
public import Harmonic.SupermeanExit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Boundary Carleson bound by Brownian exit growth

Exterior balls on a fixed finite number of scales make survival to the
outer sphere small. For a profile with stopped mean and zero exterior values
this produces a nearby point with a larger value. Interior Harnack control
forces the successive clearances into geometrically decreasing envelopes,
so the total displacement stays in a single bounded neighborhood.
-/

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology Laplacian

public section

namespace Harmonic

noncomputable section

private theorem carleson_growth_iteration {X : Type*} [MetricSpace X]
    (o : X) {r K δ growth C : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hgrowth : 1 < growth) (hC : 0 < C) (hBudget : 2 * K * δ ≤ r)
    {D : Set X} {u d : X → ℝ}
    (hBound : ∃ B : ℝ, ∀ x ∈ closedBall o (2 * r), u x ≤ B)
    (hHarnack : ∀ j : ℕ, ∀ x ∈ D ∩ closedBall o (2 * r),
      δ * (1 / 2 : ℝ) ^ j ≤ d x → u x ≤ C * growth ^ j)
    (hGrow : ∀ x ∈ D ∩ closedBall o (2 * r), d x ≤ δ → 0 < u x →
      ∃ y ∈ D, dist y x ≤ K * d x ∧ growth * u x ≤ u y) :
    ∀ p ∈ D ∩ closedBall o r, u p ≤ C := by
  intro p hp
  by_contra! hLarge
  obtain ⟨B, hB⟩ := hBound
  have hSeq (j : ℕ) : ∃ x ∈ D, dist x o ≤ r + 2 * K * δ * (1 - (1 / 2 : ℝ) ^ j) ∧
      C * growth ^ j < u x := by
    induction j with
    | zero => exact ⟨p, hp.1, by simpa using mem_closedBall.mp hp.2, by simpa using hLarge⟩
    | succ j ih =>
      obtain ⟨x, hxD, hxDist, hxLarge⟩ := ih
      have hPow0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have hPow1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hBudget0 : 0 ≤ 2 * K * δ := by positivity
      have hxBall : x ∈ closedBall o (2 * r) := mem_closedBall.mpr (hxDist.trans (by
        have h := mul_le_mul_of_nonneg_left (show 1 - (1 / 2 : ℝ) ^ j ≤ 1 by linarith) hBudget0
        linarith))
      have hxClear : d x < δ * (1 / 2 : ℝ) ^ j := by
        by_contra! h
        exact (not_le_of_gt hxLarge) (hHarnack j x ⟨hxD, hxBall⟩ h)
      have hxδ : d x ≤ δ := hxClear.le.trans (by
        simpa using mul_le_mul_of_nonneg_left hPow1 hδ.le)
      have hxPos : 0 < u x := lt_trans (by positivity) hxLarge
      obtain ⟨y, hyD, hyStep, hyLarge⟩ := hGrow x ⟨hxD, hxBall⟩ hxδ hxPos
      refine ⟨y, hyD, ?_, ?_⟩
      · calc
          dist y o ≤ dist y x + dist x o := dist_triangle ..
          _ ≤ K * (δ * (1 / 2 : ℝ) ^ j) +
              (r + 2 * K * δ * (1 - (1 / 2 : ℝ) ^ j)) :=
            add_le_add (hyStep.trans (mul_le_mul_of_nonneg_left hxClear.le hK.le)) hxDist
          _ = _ := by rw [pow_succ]; ring
      · calc
          C * growth ^ (j + 1) = growth * (C * growth ^ j) := by rw [pow_succ]; ring
          _ < growth * u x := mul_lt_mul_of_pos_left hxLarge (zero_lt_one.trans hgrowth)
          _ ≤ u y := hyLarge
  have hT : Tendsto (fun j : ℕ ↦ C * growth ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgrowth).const_mul_atTop hC
  obtain ⟨j, hj⟩ := (hT.eventually (eventually_gt_atTop B)).exists
  obtain ⟨x, -, hxDist, hxLarge⟩ := hSeq j
  have hPow0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hxBall : x ∈ closedBall o (2 * r) := mem_closedBall.mpr (hxDist.trans (by
    have h := mul_le_mul_of_nonneg_left (show 1 - (1 / 2 : ℝ) ^ j ≤ 1 by linarith)
      (show 0 ≤ 2 * K * δ by positivity)
    linarith))
  exact (not_lt_of_ge (hB x hxBall)) (hj.trans hxLarge)

private theorem nearest_compl_mem_frontier {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D) :
    ∃ x ∈ frontier D, dist p x = Metric.infDist p Dᶜ := by
  obtain ⟨x, hx, hdist⟩ := hD.isClosed_compl.exists_infDist_eq_dist hDc p
  have hd : 0 < Metric.infDist p Dᶜ :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 (notMem_compl_iff.mpr hp)
  have hBall : ball p (Metric.infDist p Dᶜ) ⊆ D := by
    intro y hy
    by_contra hyD
    have h := Metric.infDist_le_dist_of_mem (x := p) (show y ∈ Dᶜ from hyD)
    rw [dist_comm] at h
    exact (not_lt_of_ge h) (mem_ball.mp hy)
  have hxC : x ∈ closure D := by
    apply closure_mono hBall
    rw [closure_ball p hd.ne', mem_closedBall, dist_comm, hdist]
  exact ⟨x, ⟨hxC, by simpa only [hD.interior_eq, mem_compl_iff] using hx⟩, hdist.symm⟩

private theorem exists_growth_of_local_exit_mass {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) {p x : Ambient n} {R growth : ℝ}
    (hp : p ∈ D ∩ ball x R) (hgrowth : 1 < growth) {u : Ambient n → ℝ}
    (hu0 : ∀ y, 0 ≤ u y) (hzero : ∀ y ∉ D, u y = 0)
    (hpPos : 0 < u p)
    (hRep : u p = ∫ y, u y ∂harmonicMeasure (D ∩ ball x R) p)
    (hMass : (harmonicMeasure (D ∩ ball x R) p).real D ≤ 1 / (2 * growth)) :
    ∃ y ∈ D ∩ closedBall x R, growth * u p ≤ u y := by
  by_contra! hNo
  let V := D ∩ ball x R
  let μ := harmonicMeasure V p
  have hV : IsOpen V := hD.inter isOpen_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure hn p hV hVb
  have hSupport : ∀ᵐ y ∂μ, y ∈ closedBall x R := by
    exact (ae_iff.mpr (harmonicMeasure_frontier_compl hV hp)).mono fun y hy ↦
      (isClosed_closedBall.closure_subset_iff.mpr (inter_subset_right.trans ball_subset_closedBall))
        (frontier_subset_closure hy)
  have hInt : Integrable (D.indicator fun _ ↦ growth * u p) μ :=
    (integrable_const _).indicator hD.measurableSet
  have hLe : u ≤ᵐ[μ] D.indicator (fun _ ↦ growth * u p) := by
    filter_upwards [hSupport] with y hy
    by_cases hyD : y ∈ D
    · simpa only [Pi.le_def, indicator_of_mem hyD] using (hNo y ⟨hyD, hy⟩).le
    · simp only [indicator_of_notMem hyD, hzero y hyD, le_refl]
  have hEstimate : u p ≤ growth * u p * μ.real D := by
    have h := integral_mono_of_nonneg (Eventually.of_forall hu0) hInt hLe
    rw [integral_indicator hD.measurableSet, setIntegral_const, smul_eq_mul, mul_comm] at h
    exact hRep.le.trans h
  have hHalf : growth * u p * μ.real D ≤ u p / 2 := by
    calc
      _ ≤ growth * u p * (1 / (2 * growth)) :=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = _ := by field_simp
  linarith [hEstimate.trans hHalf]

/-- Exterior corkscrews and a polynomial interior Harnack bound imply a
Carleson upper bound for a continuous nonnegative profile with zero exterior
values and the local Brownian stopped mean. Both inputs are needed only in
fixed enlargements of the test ball. -/
theorem exists_carlesonBound_of_corkscrew {n : ℕ} (hn : 0 < n) {a A : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient n)} (_ : IsOpen D) (_ : Dᶜ.Nonempty)
      (o : Ambient n) {r : ℝ} (_ : 0 < r)
      {u : Ambient n → ℝ} (_ : Continuous u) (_ : ∀ x, 0 ≤ u x)
      (_ : ∀ x ∉ D, u x = 0)
      (_ : ∀ x ∈ frontier D ∩ closedBall o (3 * r), ∀ R : ℝ, R ≤ r →
        ∀ p ∈ D ∩ ball x R,
        u p = ∫ y, u y ∂harmonicMeasure (D ∩ ball x R) p)
      {M : ℝ} (_ : 0 < M)
      (_ : ∀ p ∈ D ∩ closedBall o (2 * r), u p ≤ M * (r / Metric.infDist p Dᶜ) ^ A)
      (_ : ∀ x ∈ frontier D ∩ closedBall o (3 * r), ∀ s : ℝ, 0 < s → s ≤ r →
        ∃ z : Ambient n, dist z x ≤ s ∧ ball z (a * s) ⊆ Dᶜ),
      ∀ p ∈ D ∩ closedBall o r, u p ≤ C * M := by
  obtain ⟨L, hL, q, _, hq, hEscape⟩ := exteriorBall_exit_displacement hn ha
  let growth : ℝ := max 2 ((2 : ℝ) ^ A)
  have hGrowth : 1 < growth := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  have hqReal : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (hq.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q.toReal ^ k < 1 / (2 * growth) :=
    exists_pow_lt_of_lt_one (by positivity) hqReal
  have hScale : 1 ≤ L ^ k := one_le_pow₀ hL.le
  let K : ℝ := 4 * L ^ k + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := zero_lt_one.trans_le hK1
  let C := (2 * K) ^ A
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) A
  refine ⟨C, hC, ?_⟩
  intro D hD hDc o r hr u hu hu0 hzero hRep M hM hHarnack hExterior
  let δ := r / (2 * K)
  have hδ : 0 < δ := by positivity
  have hBudget : 2 * K * δ = r := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hδr : δ ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * K)).2
    have h := mul_le_mul_of_nonneg_left hK1 hr.le
    nlinarith
  have hB : ∃ B : ℝ, ∀ y ∈ closedBall o (2 * r), u y ≤ B := by
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall o (2 * r)).exists_isMaxOn
      ⟨o, mem_closedBall_self (by positivity)⟩ hu.continuousOn
    exact ⟨u y, fun z hz ↦ hy hz⟩
  refine carleson_growth_iteration o (d := fun p ↦ Metric.infDist p Dᶜ)
    hK hδ hGrowth (mul_pos hC hM) hBudget.le hB ?_ ?_
  · intro j p hp hj
    have hpDist : 0 < Metric.infDist p Dᶜ :=
      (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 (notMem_compl_iff.mpr hp.1)
    have hGeom : r / (δ * (1 / 2 : ℝ) ^ j) = (2 * K) * 2 ^ j := by
      rw [one_div, inv_pow]
      dsimp only [δ]
      field_simp
    have hRat : r / Metric.infDist p Dᶜ ≤ (2 * K) * (2 : ℝ) ^ j := by
      rw [← hGeom]
      exact div_le_div_of_nonneg_left hr.le (by positivity) hj
    have hPow : (((2 : ℝ) ^ j) ^ A) = ((2 : ℝ) ^ A) ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        mul_comm (j : ℝ) A, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      u p ≤ M * (r / Metric.infDist p Dᶜ) ^ A := hHarnack p hp
      _ ≤ M * ((2 * K) * (2 : ℝ) ^ j) ^ A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hRat hA) hM.le
      _ = C * M * (((2 : ℝ) ^ A) ^ j) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hPow]
        dsimp only [C]
        ring
      _ ≤ C * M * growth ^ j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (mul_nonneg hC.le hM.le)
  · intro p hp hpδ hpPos
    let d := Metric.infDist p Dᶜ
    have hd : 0 < d :=
      (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 (notMem_compl_iff.mpr hp.1)
    obtain ⟨x, hx, hpx⟩ := nearest_compl_mem_frontier hD hDc hp.1
    have hxBall : x ∈ closedBall o (3 * r) := by
      have h := dist_triangle x p o
      rw [dist_comm x p, hpx] at h
      exact mem_closedBall.mpr (h.trans (by
        have := mem_closedBall.mp hp.2
        linarith [hpδ.trans hδr]))
    let inner := (2 * d) * L ^ k
    let R := 2 * inner
    let V := D ∩ ball x R
    let μ := harmonicMeasure V p
    have hInner : 0 < inner := by positivity
    have hdInner : d < inner := by
      have h := mul_le_mul_of_nonneg_left hScale (show 0 ≤ 2 * d by positivity)
      dsimp only [inner]
      linarith
    have hRp : p ∈ V :=
      ⟨hp.1, mem_ball.mpr (by rw [hpx]; change d < 2 * inner; linarith)⟩
    have hV : IsOpen V := hD.inter isOpen_ball
    have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
    have hRr : R ≤ r := by
      have hRK : R ≤ K * d := by dsimp [R, inner, K]; nlinarith
      have h := mul_le_mul_of_nonneg_left hpδ hK.le
      linarith
    have hFar : μ (closedBall x inner)ᶜ ≤ q ^ k := by
      refine hEscape hV hVb (by positivity : 0 < 2 * d)
        ⟨hRp, mem_ball.mpr (by rw [hpx]; change d < 2 * d; linarith)⟩ k ?_
      intro j hj
      have hs : 0 < (2 * d) * L ^ j := by positivity
      have hsj : (2 * d) * L ^ j ≤ inner := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL.le hj.le) (by positivity)
      obtain ⟨z, hz, hBall⟩ := hExterior x ⟨hx, hxBall⟩ _ hs
        (hsj.trans ((show inner ≤ R by dsimp [R]; linarith).trans hRr))
      exact ⟨z, hz, hBall.trans (compl_subset_compl.mpr inter_subset_left)⟩
    have hSupport : ∀ᵐ y ∂μ, y ∈ frontier V := ae_iff.mpr (harmonicMeasure_frontier_compl hV hRp)
    have hMass : μ D ≤ μ (closedBall x inner)ᶜ := by
      apply measure_mono_ae
      refine hSupport.mono fun y hy hyD ↦ ?_
      have hyV : y ∉ V := fun h ↦ hy.2 (hV.interior_eq.symm ▸ h)
      have hyNotBall : y ∉ ball x R := fun h ↦ hyV ⟨hyD, h⟩
      have hDist : R ≤ dist y x := le_of_not_gt fun h ↦ hyNotBall (mem_ball.mpr h)
      change y ∉ closedBall x inner
      exact fun h ↦ (not_le_of_gt (show inner < R by dsimp [R]; linarith))
        (hDist.trans (mem_closedBall.mp h))
    have hqk : q ^ k ≠ ⊤ := ENNReal.pow_ne_top (hq.trans ENNReal.one_lt_top).ne
    have hMassReal : μ.real D ≤ 1 / (2 * growth) := by
      have h := ENNReal.toReal_mono hqk (hMass.trans hFar)
      exact h.trans (by simpa only [ENNReal.toReal_pow] using hk.le)
    obtain ⟨y, hy, hyLarge⟩ := exists_growth_of_local_exit_mass hn hD hRp hGrowth hu0
      hzero hpPos (hRep x ⟨hx, hxBall⟩ R hRr p hRp) hMassReal
    refine ⟨y, hy.1, ?_, hyLarge⟩
    calc
      dist y p ≤ dist y x + dist x p := dist_triangle ..
      _ ≤ R + d := by rw [dist_comm x p, hpx]; gcongr; exact mem_closedBall.mp hy.2
      _ = K * d := by dsimp [R, inner, K]; ring

/-- A continuous, nonnegative profile harmonic on an open domain satisfies
the Brownian stopped mean in every bounded open subdomain. The boundary of
the subdomain may meet the original domain boundary. -/
theorem integral_harmonicMeasure_eq_of_laplacian_zero_on {n : ℕ} (hn : 0 < n)
    {D V : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVD : V ⊆ D) {p : Ambient n} (hp : p ∈ V)
    {u : Ambient n → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (huD : ContDiffOn ℝ 3 u D) (hLap : ∀ x ∈ D, (Δ u) x = 0) :
    u p = ∫ y, u y ∂harmonicMeasure V p := by
  have hVc : Vᶜ.Nonempty := hDc.mono (compl_subset_compl.mpr hVD)
  let d (y : Ambient n) := Metric.infDist y Vᶜ
  let stage (j : ℕ) : Set (Ambient n) := {y | 1 < ((j : ℝ) + 1) * d y}
  have hd : Continuous d := Metric.continuous_infDist_pt Vᶜ
  have hOpen (j : ℕ) : IsOpen (stage j) := isOpen_lt continuous_const (continuous_const.mul hd)
  have hCl (j : ℕ) : closure (stage j) ⊆ V := by
    have hIncl : closure (stage j) ⊆ {y | 1 ≤ ((j : ℝ) + 1) * d y} :=
      closure_minimal (fun y hy ↦ show 1 ≤ ((j : ℝ) + 1) * d y from
        (show 1 < ((j : ℝ) + 1) * d y from hy).le)
        (isClosed_le continuous_const (continuous_const.mul hd))
    intro y hy
    by_contra hyV
    have hdy : d y = 0 := Metric.infDist_zero_of_mem (show y ∈ Vᶜ from hyV)
    have h := hIncl hy
    change 1 ≤ ((j : ℝ) + 1) * d y at h
    norm_num [hdy] at h
  have hStageV (j : ℕ) : stage j ⊆ V := subset_closure.trans (hCl j)
  have hMono : Monotone stage := by
    intro j k hj y hy
    exact hy.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_succ hj) Metric.infDist_nonneg)
  have hUnion : (⋃ j, stage j) = V := by
    refine subset_antisymm (iUnion_subset hStageV) ?_
    intro y hy
    have hPos : 0 < d y :=
      (hV.isClosed_compl.notMem_iff_infDist_pos hVc).1 (notMem_compl_iff.mpr hy)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / d y)
    exact mem_iUnion.mpr ⟨j, (div_lt_iff₀ hPos).mp (hj.trans (lt_add_one (j : ℝ)))⟩
  have hpEv : ∀ᶠ j in atTop, p ∈ stage j := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hUnion.symm ▸ hp)
    filter_upwards [eventually_ge_atTop j] with k hk using hMono hk hj
  obtain ⟨z, _, hz⟩ := hVb.isCompact_closure.exists_isMaxOn
    ⟨p, subset_closure hp⟩ hu.continuousOn
  let test : BoundedContinuousFunction (Ambient n) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ min (u z) (u y))
      (continuous_const.min hu) (u z) (fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 z) (hu0 y))]
        exact min_le_left _ _)
  have hTestEq {W : Set (Ambient n)} (hW : IsOpen W) (hpW : p ∈ W) (hWV : W ⊆ V) :
      (∫ y, test y ∂harmonicMeasure W p) = ∫ y, u y ∂harmonicMeasure W p := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hW hpW)] with y hy
    exact min_eq_right (hz ((closure_mono hWV) (frontier_subset_closure hy)))
  have hStageMean : ∀ᶠ j in atTop, (∫ y, test y ∂harmonicMeasure (stage j) p) = u p := by
    filter_upwards [hpEv] with j hP
    rw [hTestEq (hOpen j) hP (hStageV j)]
    have hBound := hVb.subset (hStageV j)
    have hSub := (hCl j).trans hVD
    have hUp := integral_harmonicMeasure_le_of_laplacian_nonpos hn p (hOpen j) hBound hP
      hD hSub huD (fun y hy ↦ (hLap y (hVD (hStageV j hy))).le)
    have hLow := integral_harmonicMeasure_le_of_laplacian_nonpos hn p (hOpen j) hBound hP
      hD hSub huD.neg (fun y hy ↦ by
        change (Δ (-u)) y ≤ 0
        rw [InnerProductSpace.laplacian_neg]
        change -((Δ u) y) ≤ 0
        rw [hLap y (hVD (hStageV j hy)), neg_zero])
    change (∫ y, -u y ∂harmonicMeasure (stage j) p) ≤ -u p at hLow
    rw [integral_neg] at hLow
    exact le_antisymm hUp (neg_le_neg_iff.mp hLow)
  have hFin : ∀ᵐ path ∂euclideanWiener n p, exitTime (⋃ j, stage j) path ≠ ⊤ := by
    rw [hUnion]
    exact euclideanWiener_ae_finiteExit hn p hVb
  have hLim : Tendsto (fun j ↦ ∫ y, test y ∂harmonicMeasure (stage j) p) atTop
      (𝓝 (∫ y, test y ∂harmonicMeasure V p)) := by
    simpa only [harmonicMeasure_eq_firstExitLaw, hUnion] using
      tendsto_integral_firstExitLaw_iUnion hOpen hMono (euclideanWiener n p) hFin test
  have hConst : Tendsto (fun j ↦ ∫ y, test y ∂harmonicMeasure (stage j) p) atTop (𝓝 (u p)) :=
    tendsto_const_nhds.congr' (hStageMean.mono fun _ hy ↦ hy.symm)
  exact (tendsto_nhds_unique hConst hLim).trans (hTestEq hV hp Subset.rfl)

/-- The Carleson bound for a continuous nonnegative profile, harmonic in
the domain and zero on its exterior. -/
theorem exists_carlesonBound_of_harmonic_corkscrew {n : ℕ} (hn : 0 < n) {a A : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient n)} (_ : IsOpen D) (_ : Dᶜ.Nonempty)
      (o : Ambient n) {r : ℝ} (_ : 0 < r)
      {u : Ambient n → ℝ} (_ : Continuous u) (_ : ∀ x, 0 ≤ u x)
      (_ : ∀ x ∉ D, u x = 0)
      (_ : ContDiffOn ℝ 3 u D) (_ : ∀ x ∈ D, (Δ u) x = 0)
      {M : ℝ} (_ : 0 < M)
      (_ : ∀ p ∈ D ∩ closedBall o (2 * r), u p ≤ M * (r / Metric.infDist p Dᶜ) ^ A)
      (_ : ∀ x ∈ frontier D ∩ closedBall o (3 * r), ∀ s : ℝ, 0 < s → s ≤ r →
        ∃ z : Ambient n, dist z x ≤ s ∧ ball z (a * s) ⊆ Dᶜ),
      ∀ p ∈ D ∩ closedBall o r, u p ≤ C * M := by
  obtain ⟨C, hC, h⟩ := exists_carlesonBound_of_corkscrew hn ha hA
  refine ⟨C, hC, ?_⟩
  intro D hD hDc o r hr u hu hu0 hzero huD hLap M hM hHarnack hExterior
  refine h hD hDc o hr hu hu0 hzero (fun x _ R _ p hp ↦ ?_) hM hHarnack hExterior
  exact integral_harmonicMeasure_eq_of_laplacian_zero_on hn hD hDc (hD.inter isOpen_ball)
    (isBounded_ball.subset inter_subset_right) inter_subset_left hp hu hu0 huD hLap

end

end Harmonic
