module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Pointwise ergodic theorem for real integrable observables

We use the maximal ergodic inequality to bound the orbit limsup. The
limsup is invariant by the first-term recursion for Birkhoff sums.
-/

open Filter Function MeasureTheory Set
open scoped Topology

namespace Harmonic

public section

variable {α : Type*}
variable {T : α → α} {g : α → ℝ}

/-- The extended-real upper limit of an orbit's Birkhoff averages. -/
@[expose] noncomputable def birkhoffLimsup (T : α → α) (g : α → ℝ) (x : α) : EReal :=
  limsup (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) atTop

private theorem natCast_mul_birkhoffAverage (n : ℕ) (x : α) :
    (n : ℝ) * birkhoffAverage ℝ T g n x = birkhoffSum T g n x := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [birkhoffAverage, smul_eq_mul, Nat.cast_ne_zero.mpr hn]

private theorem birkhoffAverage_succ_balance (n : ℕ) (x : α) :
    ((n : ℝ) + 1) * birkhoffAverage ℝ T g (n + 1) x =
      g x + (n : ℝ) * birkhoffAverage ℝ T g n (T x) := by
  rw [← Nat.cast_succ, natCast_mul_birkhoffAverage, natCast_mul_birkhoffAverage,
    birkhoffSum_succ_apply']

private theorem eventually_average_shift_lt (x : α) {r s : ℝ} (hrs : r < s)
    (h : ∀ᶠ n in atTop, birkhoffAverage ℝ T g n x < r) :
    ∀ᶠ n in atTop, birkhoffAverage ℝ T g n (T x) < s := by
  have hshift := (tendsto_add_atTop_nat 1).eventually h
  have hlim : Tendsto (fun n : ℕ ↦ r + (r - g x) / (n : ℝ)) atTop (𝓝 (r + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hupper : ∀ᶠ n : ℕ in atTop, r + (r - g x) / (n : ℝ) < s :=
    hlim.eventually_lt_const (by simpa using hrs)
  filter_upwards [hshift, hupper, eventually_gt_atTop (0 : ℕ)] with n hn hsn hn0
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hmul := mul_lt_mul_of_pos_left hn (show 0 < (n : ℝ) + 1 by positivity)
  have hu := (div_lt_iff₀ hnpos).mp (show (r - g x) / (n : ℝ) < s - r by linarith)
  have hbal := birkhoffAverage_succ_balance (T := T) (g := g) n x
  apply lt_of_mul_lt_mul_left ?_ hnpos.le
  nlinarith only [hmul, hu, hbal]

private theorem eventually_average_unshift_lt (x : α) {r s : ℝ} (hrs : r < s)
    (h : ∀ᶠ n in atTop, birkhoffAverage ℝ T g n (T x) < r) :
    ∀ᶠ n in atTop, birkhoffAverage ℝ T g n x < s := by
  have hlim : Tendsto (fun n : ℕ ↦ r + (g x - r) / ((n : ℝ) + 1)) atTop
      (𝓝 (r + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (show Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop by
        simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hupper : ∀ᶠ n : ℕ in atTop, r + (g x - r) / ((n : ℝ) + 1) < s :=
    hlim.eventually_lt_const (by simpa using hrs)
  have hh : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T g (n + 1) x < s := by
    filter_upwards [h, hupper] with n hn hsn
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    have hu := (div_lt_iff₀ hnpos).mp
      (show (g x - r) / ((n : ℝ) + 1) < s - r by linarith)
    have hbal := birkhoffAverage_succ_balance (T := T) (g := g) n x
    apply lt_of_mul_lt_mul_left ?_ hnpos.le
    nlinarith only [hmul, hu, hbal]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hh
  refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hN m (by omega)

/-- Dropping the first point of the orbit preserves the extended-real upper limit
of its Birkhoff averages. -/
theorem birkhoffLimsup_comp (x : α) :
    birkhoffLimsup T g (T x) = birkhoffLimsup T g x := by
  unfold birkhoffLimsup
  apply le_antisymm
  · refine (limsup_le_iff).2 fun z hz ↦ ?_
    obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real hz
    obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hs₁
    have hr := (eventually_lt_of_limsup_lt hr₁).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    exact (eventually_average_shift_lt x (EReal.coe_lt_coe_iff.mp hr₂) hr).mono
      fun _ hn ↦ (EReal.coe_lt_coe_iff.mpr hn).trans hs₂
  · refine (limsup_le_iff).2 fun z hz ↦ ?_
    obtain ⟨s, hs₁, hs₂⟩ := EReal.exists_between_coe_real hz
    obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hs₁
    have hr := (eventually_lt_of_limsup_lt hr₁).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    exact (eventually_average_unshift_lt x (EReal.coe_lt_coe_iff.mp hr₂) hr).mono
      fun _ hn ↦ (EReal.coe_lt_coe_iff.mpr hn).trans hs₂

variable [MeasurableSpace α] {μ : Measure α}

theorem aemeasurable_birkhoffLimsup (hT : MeasurePreserving T μ μ)
    (hg : Integrable g μ) : AEMeasurable (birkhoffLimsup T g) μ := by
  change AEMeasurable (fun x ↦
    limsup (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) atTop) μ
  simp only [limsup_eq_iInf_iSup_of_nat']
  exact .iInf fun n ↦ .iSup fun k ↦
    measurable_coe_real_ereal.comp_aemeasurable
      (aestronglyMeasurable_birkhoffAverage (R := ℝ) (n := k + n)
        hT.quasiMeasurePreserving hg.aestronglyMeasurable).aemeasurable

omit [MeasurableSpace α] in
private theorem birkhoffSumSup_sub_pos_of_lt_limsup (x : α) {a : ℝ}
    (ha : (a : EReal) < birkhoffLimsup T g x) :
    0 < birkhoffSumSup T (g - fun _ ↦ a) x := by
  have h : ∃ᶠ n : ℕ in atTop, (a : EReal) < ((birkhoffAverage ℝ T g n x : ℝ) : EReal) :=
    frequently_lt_of_lt_limsup (h := ha)
  obtain ⟨n, hn, hnpos⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hn)
    (Nat.cast_pos.mpr hnpos : 0 < (n : ℝ))
  rw [natCast_mul_birkhoffAverage] at hmul
  have hsum : 0 < birkhoffSum T (g - fun _ ↦ a) n x := by
    rw [birkhoffSum_sub_apply, birkhoffSum_const, nsmul_eq_mul]
    exact sub_pos.mpr hmul
  exact (EReal.coe_pos.mpr hsum).trans_le
    (le_iSup (fun n ↦ ((birkhoffSum T (g - fun _ ↦ a) n x : ℝ) : EReal)) n)

/-- On an ergodic probability space, the upper limit of the real Birkhoff averages
is almost everywhere at most the integral of the observable. -/
theorem ae_birkhoffLimsup_le_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, birkhoffLimsup T g x ≤ ((∫ y, g y ∂μ : ℝ) : EReal) := by
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀
    (aemeasurable_birkhoffLimsup hT.toMeasurePreserving hg).nullMeasurable
    (ae_of_all μ (birkhoffLimsup_comp (T := T) (g := g)))
  suffices h : c ≤ ((∫ y, g y ∂μ : ℝ) : EReal) by
    exact hc.mono fun x hx ↦ hx ▸ h
  by_contra! h
  obtain ⟨a, ha, hc'⟩ := EReal.exists_between_coe_real h
  have ha' : (∫ y, g y ∂μ) < a := EReal.coe_lt_coe_iff.mp ha
  let E := {x | 0 < birkhoffSumSup T (g - fun _ ↦ a) x}
  have hE : E =ᵐ[μ] univ := eventuallyEqSet_iff.mpr <| hc.mono fun x hx ↦ by
    have hx' : (a : EReal) < birkhoffLimsup T g x := by simpa [hx] using hc'
    simp [E, birkhoffSumSup_sub_pos_of_lt_limsup x hx']
  have hPos := setIntegral_birkhoffSumSup_nonneg μ hT.toMeasurePreserving
    (hg.sub (integrable_const a))
  change 0 ≤ ∫ x in E, (g x - a) ∂μ at hPos
  rw [Measure.restrict_congr_set hE, Measure.restrict_univ,
    integral_sub hg (integrable_const a)] at hPos
  simp at hPos
  linarith

/-- Birkhoff's pointwise ergodic theorem for real integrable observables
on an ergodic probability space. -/
theorem ae_tendsto_birkhoffAverage_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  filter_upwards [ae_birkhoffLimsup_le_integral hT hg,
    ae_birkhoffLimsup_le_integral hT hg.neg] with x hUpper hNeg
  apply EReal.tendsto_coe.mp
  refine tendsto_of_le_liminf_of_limsup_le ?_ hUpper
  have h : birkhoffLimsup T (-g) x =
      -liminf (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) atTop := by
    rw [birkhoffLimsup, ← EReal.limsup_neg]
    congr 1
    funext n
    change ((birkhoffAverage ℝ T (-g) n x : ℝ) : EReal) =
      -((birkhoffAverage ℝ T g n x : ℝ) : EReal)
    rw [birkhoffAverage_neg_apply, EReal.coe_neg]
  have hIntegral : (∫ y, (-g) y ∂μ) = -(∫ y, g y ∂μ) := integral_neg g
  rw [h, hIntegral, EReal.coe_neg] at hNeg
  exact EReal.neg_le_neg_iff.mp hNeg

end

end Harmonic
