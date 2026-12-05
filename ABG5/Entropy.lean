module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ABG5
open Filter Set
open scoped BigOperators

/-- Concentration for *every* list of at most k children, with no ordering or
finiteness assumption on the alphabet. Finite one-letter entropy is explicit. -/
theorem entropy_of_list_bound {ι : Type*} (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hprob : HasSum p 1) (hent : Summable fun i => Real.negMulLog (p i))
    {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hlists : ∀ S : Finset ι, S.card ≤ k → ∑ i ∈ S, p i ≤ ε) :
    (1-ε)*Real.log k ≤ ∑' i, Real.negMulLog (p i) := by
  classical
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have ht : (0:ℝ) < 1/k := by positivity
  have hfinite : {i | 1/(k:ℝ) ≤ p i}.Finite := by
    have h := Filter.mem_cofinite.mp (hprob.summable.tendsto_cofinite_zero.eventually_lt_const ht)
    simpa [Set.compl_ofPred, not_lt] using h
  let S := hfinite.toFinset
  have hmem (i : ι) : i ∈ S ↔ 1/(k:ℝ) ≤ p i := hfinite.mem_toFinset
  have hone (i : ι) : p i ≤ 1 := hprob.tsum_eq ▸ hprob.summable.le_tsum i (fun j _ => hp j)
  have hmass := hprob.summable.sum_le_tsum S (fun i _ => hp i)
  rw [hprob.tsum_eq] at hmass
  have hcard : S.card ≤ k := by
    have h := Finset.sum_le_sum (s := S) (f := fun _ => 1/(k:ℝ)) (g := p)
      (fun i hi => (hmem i).mp hi)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h
    have hc : (S.card : ℝ) ≤ k := by simpa using (div_le_iff₀ hkR).mp (h.trans hmass)
    exact_mod_cast hc
  have htail := hprob.summable.sum_add_tsum_subtype_compl S
  rw [hprob.tsum_eq] at htail
  have htMass : 1-ε ≤ ∑' i : {i // i ∉ S}, p i := by linarith [hlists S hcard]
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hpoint (i : {i // i ∉ S}) : p i * Real.log k ≤ Real.negMulLog (p i) := by
    rcases (hp i).eq_or_lt with hz | hz
    · simp [← hz]
    · have hsmall : p i ≤ 1/(k:ℝ) := le_of_lt (lt_of_not_ge (fun h => i.property ((hmem i).mpr h)))
      have hl := Real.log_le_log hz hsmall
      rw [one_div, Real.log_inv] at hl
      have hm := mul_le_mul_of_nonneg_left (show Real.log k ≤ -Real.log (p i) by linarith) (hp i)
      simpa [Real.negMulLog, mul_neg, neg_mul] using hm
  have hsub := hprob.summable.subtype (fun i => i ∉ S)
  have htailEntropy := (hsub.mul_right (Real.log k)).tsum_le_tsum hpoint
    (hent.subtype (fun i => i ∉ S))
  change (∑' i : {i // i ∉ S}, p i * Real.log k) ≤ _ at htailEntropy
  rw [tsum_mul_right] at htailEntropy
  have hnonneg (i : ι) := Real.negMulLog_nonneg (hp i) (hone i)
  have he := hent.sum_add_tsum_subtype_compl S
  have hsnonneg : 0 ≤ ∑ i ∈ S, Real.negMulLog (p i) := Finset.sum_nonneg (fun i _ => hnonneg i)
  exact (mul_le_mul_of_nonneg_right htMass hlog).trans (htailEntropy.trans (by linarith))

/-- An exponential bound on integer overshoot tails controls their entire
tail-sum, with no dependence on the number of retained truncation levels. -/
theorem overshoot_tail_sum (tail : ℕ → ℝ) {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hn : ∀ j, 0 ≤ tail j) (h : ∀ j, tail j ≤ C * ρ^j) :
    Summable tail ∧ ∑' j, tail j ≤ C * (1-ρ)⁻¹ := by
  have hgeom := (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left C
  have hsum := Summable.of_nonneg_of_le hn h hgeom.summable
  exact ⟨hsum, hgeom.tsum_eq ▸ hsum.tsum_le_tsum h hgeom.summable⟩

/-- Summing level tails is exactly the mean nonnegative integer overshoot.
The identity remains valid when the expectation is infinite. -/
theorem overshoot_tail_identity {ι : Type*} (p : ι → ENNReal) (J : ι → ℕ) :
    ∑' i, (J i : ENNReal) * p i = ∑' j : ℕ, ∑' i, if j < J i then p i else 0 := by
  rw [tsum_comm]
  apply tsum_congr
  intro i
  rw [tsum_eq_sum (s := Finset.range (J i)) (by
    intro j hj
    rw [Finset.mem_range] at hj
    simp [hj])]
  simp [Finset.sum_ite, Finset.filter_true_of_mem, nsmul_eq_mul]

/-- Bounded mutual-information defect makes the normalized block entropies
uniform approximants, hence the entropy rate varies continuously. -/
theorem entropy_rate_continuous {X : Type*} [TopologicalSpace X] (H : ℕ → X → ℝ)
    (h : X → ℝ) (C : ℝ) (hH : ∀ n, Continuous (H n))
    (upperBound : ∀ n x, h x ≤ H n x / ((n:ℝ)+1))
    (lowerBound : ∀ n x, H n x / ((n:ℝ)+1) - C / ((n:ℝ)+1) ≤ h x) :
    Continuous h := by
  have hb : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)
  apply TendstoUniformly.continuous (F := fun n x => H n x / ((n:ℝ)+1)) (p := atTop)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hb.eventually_lt_const hε] with n hn x
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (upperBound n x))]
    linarith [lowerBound n x]
  · exact (Filter.Eventually.of_forall (fun n => (hH n).div_const _)).frequently

end ABG5
