module

public import ABG5.PhaseChains
public import Harmonic.FluxDoubling

@[expose] public section

namespace ABG5

open Harmonic Metric MeasureTheory Set
open scoped ENNReal

/-- The variable geometric chain supplies the analytic Harnack chain
with its original length and step radii. -/
theorem VariableClearedBallChain.interiorHarnackChain {n : ℕ} {D : Set (Ambient n)}
    {x y : Ambient n} {N : ℕ} (h : VariableClearedBallChain D x y N) :
    Nonempty (InteriorHarnackChain D x y N) := by
  obtain ⟨f, s, hf₀, hfN, hstep⟩ := h
  refine ⟨⟨f, s, hf₀, hfN, fun i hi => (hstep i hi).1,
    fun i hi => (hstep i hi).2.1, ?_⟩⟩
  intro i hi
  exact (ball_subset_ball (by linarith [(hstep i hi).1] : 2*s i ≤ 4*s i)).trans
    (hstep i hi).2.2.2

private theorem dyadic_level_of_ratio {v : ℝ} (hv : 1 ≤ v) :
    ∃ J : ℕ, v < (2:ℝ)^J ∧ (J:ℝ) ≤ Real.log v / Real.log 2 + 2 := by
  have hvpos := zero_lt_one.trans_le hv
  let j := ⌈Real.logb 2 v⌉₊
  have hj : v ≤ (2:ℝ)^j := (ceil_logb_two_le_iff hvpos j).mp le_rfl
  have hlog₀ := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hv
  have hj' : (j:ℝ) ≤ Real.log v / Real.log 2 + 1 := (Nat.ceil_lt_add_one hlog₀).le
  refine ⟨j+1, ?_, ?_⟩
  · rw [pow_succ]
    exact hj.trans_lt (by linarith [pow_pos (by norm_num : (0:ℝ) < 2) j])
  · push_cast
    linarith

/-- In an observation ball the explicit dyadic budget gives the
logarithmic analytic chain bound from any interior point to the
reference interior corkscrew. The additive constant also covers
points whose clearance exceeds the logarithm's reference scale. -/
theorem log_harnackChain_of_bounded_phase_test {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {A a aperture : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a)
    (hap : 0 < aperture) {N : ℕ} (hchain : BoundedPhaseChainTest D (frontier D) A aperture N)
    (hballs : TwoSidedPhaseBalls D a) {x w p : Ambient n} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ frontier D) (hw : w ∈ ball x (r/8)) (hwball : ball w (a*r/8) ⊆ D)
    (hp : p ∈ D ∩ closedBall x (8*r)) :
    ∃ (m : ℕ) (_ : InteriorHarnackChain D p w m),
      (m:ℝ) ≤ 1+7*(N:ℝ) + (2*(N:ℝ)/Real.log 2)*Real.log (1152/a) +
        (2*(N:ℝ)/Real.log 2)*Real.log ((4*r)/infDist p Dᶜ) := by
  have hxnot : x ∈ Dᶜ := fun hxx => hx.2 (by rwa [hD.interior_eq])
  have hne : Dᶜ.Nonempty := ⟨x, hxnot⟩
  let d := infDist p Dᶜ
  have hd : 0 < d :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hp.1)
  have hdUpper : d ≤ 8*r := (infDist_le_dist_of_mem hxnot).trans hp.2
  let δ := min d (a*r/8)
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hpδ : ball p δ ⊆ D := by
    intro y hy
    by_contra h
    have hy' : dist y p < δ := hy
    have hdist := infDist_le_dist_of_mem (x := p) (show y ∈ Dᶜ from h)
    rw [dist_comm] at hdist
    linarith [min_le_left d (a*r/8)]
  have hwδ : ball w δ ⊆ D := (ball_subset_ball (min_le_right _ _)).trans hwball
  let ratio := (9*r)/δ
  have hratio : 1 ≤ ratio := by
    apply (le_div_iff₀ hδ).mpr
    have haR := mul_le_mul_of_nonneg_right ha₁ hr.le
    linarith [min_le_right d (a*r/8)]
  have hratio₀ : 0 < ratio := zero_lt_one.trans_le hratio
  have hpDist : dist p w ≤ ratio*δ := by
    have h₁ : dist p x ≤ 8*r := hp.2
    have h₂ : dist x w < r/8 := by simpa only [dist_comm] using (show dist w x < r/8 from hw)
    dsimp [ratio]
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith [dist_triangle p x w]
  obtain ⟨J, hJ, hJlog⟩ := dyadic_level_of_ratio
    (show 1 ≤ 8*ratio by linarith)
  have hcork (z : Ambient n) (hz : z ∈ frontier D) (s : ℝ) (hs : 0 < s) :
      ∃ y : Ambient n, dist y z ≤ s ∧ ball y (a*s) ⊆ D := by
    obtain ⟨y, _, hy, _⟩ := hballs z hz s hs
    exact ⟨y, ((hy (mem_ball_self (mul_pos ha hs))).2 : dist y z < s).le,
      hy.trans inter_subset_left⟩
  obtain ⟨m, hm, hvar⟩ := variable_chains_of_bounded_phase_test_with_budget hD hne
    ha ha₁ hA hap hchain hcork ratio hJ δ hδ p w hpδ hwδ hpDist
  obtain ⟨hactual⟩ := hvar.interiorHarnackChain
  refine ⟨m, hactual, ?_⟩
  let t := (4*r)/d
  let B := 1152/a
  have ht : 0 < t := by dsimp [t]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have htHalf : 1/2 ≤ t := (le_div_iff₀ hd).mpr (by linarith)
  have hratioB : 8*ratio ≤ B*t := by
    by_cases hcase : d ≤ a*r/8
    · have he : 8*ratio = 18*t := by
        dsimp [ratio, δ, t]
        rw [min_eq_left hcase]
        ring
      have hB18 : 18 ≤ B := (le_div_iff₀ ha).mpr (by linarith)
      rw [he]
      exact mul_le_mul_of_nonneg_right hB18 ht.le
    · have he : 8*ratio = B*(1/2) := by
        dsimp [ratio, δ, B]
        rw [min_eq_right (le_of_not_ge hcase)]
        field_simp
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left htHalf hB.le
  have hLog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ) < 8) hratio₀) hratioB
  rw [Real.log_mul hB.ne' ht.ne'] at hLog
  have hln2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hJ' : (J:ℝ) ≤ (Real.log B + Real.log t)/Real.log 2 + 2 :=
    hJlog.trans (add_le_add (div_le_div_of_nonneg_right hLog hln2.le) le_rfl)
  have hmR : (m:ℝ) ≤ 1 + ((N:ℝ)*((J:ℝ)+1)+(N:ℝ)+(N:ℝ)*((J:ℝ)+1)) := by
    exact_mod_cast hm
  calc
    (m:ℝ) ≤ 1+3*(N:ℝ)+2*(N:ℝ)*(J:ℝ) := by linarith
    _ ≤ 1+3*(N:ℝ)+2*(N:ℝ)*((Real.log B + Real.log t)/Real.log 2 + 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2*(N:ℝ) by positivity))
    _ = _ := by dsimp [B, t, d]; ring

/-- Uniform fixed-ratio phase chains and two-sided corkscrews imply
doubling of the actual planar entrance measure on all boundary balls.
The theorem uses the entrance potential and the logarithmic-chain
Carleson comparison. -/
theorem planarEntranceMeasure_doubling_of_bounded_phase_test (n : ℕ)
    {A a aperture : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a) (hap : 0 < aperture)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient (n+1))} (hD : IsOpen D)
      (_ : IsConnected D) (_ : Harmonic.upperHalfSpace n ⊆ D) {H : ℝ}
      (_ : ∀ y ∈ D, -H ≤ planarHeight y)
      (_ : TwoSidedPhaseBalls D a) (_ : BoundedPhaseChainTest D (frontier D) A aperture N)
      (x : Ambient (n+1)) (_ : x ∈ frontier D) (r : ℝ) (_ : 0 < r),
      0 < Harmonic.planarEntranceMeasure hD (ball x r) ∧
        Harmonic.planarEntranceMeasure hD (ball x (2*r)) ≤
          ENNReal.ofReal C * Harmonic.planarEntranceMeasure hD (ball x r) := by
  let m₁ : ℝ := 2*(N:ℝ)/Real.log 2
  let m₀ : ℝ := 1+7*(N:ℝ)+m₁*Real.log (1152/a)
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hm₁ : 0 ≤ m₁ := by dsimp [m₁]; positivity
  obtain ⟨C, hC, hdoubling⟩ :=
    planarEntranceMeasure_doubling_of_log_harnackChains n
      (m₀ := m₀) (m₁ := m₁) ha ha₁ hm₁
  refine ⟨C, hC, ?_⟩
  intro D hD hconn hUpper H hLower hballs hchain x hx r hr
  have hext (b : Ambient (n+1)) (hb : b ∈ frontier D) (s : ℝ) (hs : 0 < s) :
      ∃ z, dist z b ≤ s ∧ ball z (a*s) ⊆ Dᶜ := by
    obtain ⟨_, z, _, hz⟩ := hballs b hb s hs
    exact ⟨z, ((hz (mem_ball_self (mul_pos ha hs))).2 : dist z b < s).le,
      hz.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))⟩
  obtain ⟨w, z, hw, hz⟩ := hballs x hx (r/8) (by positivity)
  have hs : 0 < a*(r/8) := by positivity
  have hwr : w ∈ ball x (r/8) := (hw (mem_ball_self hs)).2
  have hzr : z ∈ ball x (r/8) := (hz (mem_ball_self hs)).2
  have hwb : ball w (a*r/8) ⊆ D := by
    rw [mul_div_assoc]
    exact hw.trans inter_subset_left
  have hzb : ball z (a*r/8) ⊆ Dᶜ := by
    rw [mul_div_assoc]
    exact hz.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))
  refine hdoubling hD hconn hUpper hLower ?_ x hr z w hzr hwr hzb hwb ?_ ?_
  · intro b hb
    exact ⟨a, 1, ha, zero_lt_one, fun s hs _ => hext b hb s hs⟩
  · intro p hp
    exact log_harnackChain_of_bounded_phase_test hD ha ha₁ hA hap hchain hballs hr hx hwr hwb hp
  · intro b hb s hs _
    exact hext b hb.1 s hs

/-- A single uniform bilateral phase-model assumption suffices for
doubling of the planar entrance flux of outward domains of finite depth.
The doubling constant depends uniformly on the model constant and
dimension. -/
theorem planarEntranceMeasure_doubling_of_bilateral_phase_models (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient (n+1))} (hD : IsOpen D)
      (_ : IsConnected D) (_ : Harmonic.upperHalfSpace n ⊆ D) {H : ℝ}
      (_ : ∀ y ∈ D, -H ≤ planarHeight y)
      (_ : ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient (n+1)),
        UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r))
      (x : Ambient (n+1)) (_ : x ∈ frontier D) (r : ℝ) (_ : 0 < r),
      0 < Harmonic.planarEntranceMeasure hD (ball x r) ∧
        Harmonic.planarEntranceMeasure hD (ball x (2*r)) ≤
          ENNReal.ofReal C * Harmonic.planarEntranceMeasure hD (ball x r) := by
  let a := 1/(4*K)
  let A := 32*K
  let aperture := 1/(32*K^2)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAa : 8 ≤ A*a := by
    have he : A*a = 8 := by dsimp [A,a]; field_simp; norm_num
    rw [he]
  have hap : 0 < aperture := by dsimp [aperture]; positivity
  have hMsmall : 1 ≤ M := by
    have h := mul_le_mul (by linarith : (1:ℝ) ≤ K+3) hA zero_le_one (by positivity)
    simpa only [one_mul] using h.trans hM
  have hεsmall : ε ≤ a := hεK.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  obtain ⟨N, hN⟩ := exists_nat_ge (32*K^3*A)
  obtain ⟨C, hC, h⟩ := planarEntranceMeasure_doubling_of_bounded_phase_test n ha ha₁ hAa hap N
  refine ⟨C, hC, ?_⟩
  intro D hD hConnected hUpper H hLower hModels x hx r hr
  have hCorkscrews := twoSidedPhaseBalls_of_local_comparison hD hK hMsmall hε hεsmall hModels
  have hTest : BoundedPhaseChainTest D (frontier D) A aperture N := by
    intro z hz s hs p q hpz hpq hp hq
    obtain ⟨V, hv, hc⟩ := hModels z hz s hs
    rw [show aperture*s = s/(32*K^2) by dsimp [aperture]; ring]
    exact clearedBallChain_of_local_comparison hA hK hM hε hεK hs hp hq hpz hpq
      hc.solid hc.solid_rev hv.fluid hN
  exact h hD hConnected hUpper hLower hCorkscrews hTest x hx r hr

end ABG5
