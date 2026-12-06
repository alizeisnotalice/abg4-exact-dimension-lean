module

public import ABG5.NestedGrid
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace ABG5
open Harmonic Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

/-- At each relevant scale, a genuine exterior ball is present within one
scale length of the old exit point. The scale may depend on the stage. -/
def HoleScales {n : ℕ} (U : Set (Ambient n)) (x : Ambient n) (a r L : ℝ) (K : ℕ) : Prop :=
  ∀ j < K, ∃ z : Ambient n, dist z x ≤ r*L^j ∧ ball z (a*(r*L^j)) ⊆ Uᶜ

/-- A geometric moving-grid estimate for ordinary finite-pole harmonic
measure. Both the numerator and the possible loss of denominator are controlled. -/
theorem corkscrew_root_transfer_of_ae_finite {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ENNReal, 0 < q ∧ q < 1 ∧
    ∀ (D U : Set (Ambient n)) (p : Ambient n),
      IsOpen D → IsOpen U → D ⊆ U → p ∈ D → FiniteExits U →
    ∀ (B E : Set (Ambient n)), MeasurableSet B → MeasurableSet E → U \ D ⊆ B →
    ∀ (r s : ℝ) (K k : ℕ), 0 < r → r*L^K ≤ s →
      (∀ x ∈ frontier D, x ∈ B → x ∉ E → x ∈ U → HoleScales U x a r L K) →
      (∀ x ∈ B, x ∉ E → closedBall x s ⊆ B) →
    ∀ (m δ : ENNReal), harmonicMeasure D p E ≤ δ →
      (∀ T : Finset (Grid n), T.card ≤ k*3^n → harmonicMeasure D p (B ∩ cellEvent s T) ≤ m) →
      (∀ S : Finset (Grid n), S.card ≤ k →
        harmonicMeasure U p (B ∩ cellEvent s S) ≤ m+δ+q^K) ∧
      harmonicMeasure D p B ≤ harmonicMeasure U p B + δ + q^K := by
  obtain ⟨L,hL,q,hq,hq',hshell⟩ := exteriorBall_exit_displacement_of_ae_finite hn ha
  refine ⟨L,hL,q,hq,hq',?_⟩
  intro D U p hD hU hsub hp hb B E hB hE hfoot r s K k hr hscale holes hclear m δ hex old
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hs : 0 < s := (mul_pos hr (pow_pos hLpos _)).trans_le hscale
  have hfr : ∀ᵐ x ∂harmonicMeasure D p, x ∈ frontier D := mem_ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)
  have hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ q^K := by
    filter_upwards [hfr] with x hx hxB hxE
    by_cases hIn : x ∈ U
    · apply le_trans (measure_mono (t := (closedBall x (r*L^K))ᶜ) ?_)
        (hshell hU hb hr ⟨hIn,mem_ball_self hr⟩ K (holes x hx hxB hxE hIn))
      intro y hy
      exact fun h => (not_lt_of_ge (h.trans hscale)) hy
    · have hset : MeasurableSet {y : Ambient n | s < dist y x} :=
        measurableSet_lt measurable_const (measurable_id.dist measurable_const)
      rw [harmonicMeasure_of_notMem hU hIn, Measure.dirac_apply' _ hset]
      simp [hs.le.not_gt]
  exact ⟨nested_root_grid_transfer_of_ae_finite p hD hU hsub hp hb hs B E hB hE hfoot hex old hmove,
    retained_root_mass_of_ae_finite p hD hU hsub hb B E hB hE hex hclear hmove⟩

theorem corkscrew_root_transfer {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ENNReal, 0 < q ∧ q < 1 ∧
    ∀ (D U : Set (Ambient n)) (p : Ambient n),
      IsOpen D → IsOpen U → D ⊆ U → p ∈ D → Bornology.IsBounded U →
    ∀ (B E : Set (Ambient n)), MeasurableSet B → MeasurableSet E → U \ D ⊆ B →
    ∀ (r s : ℝ) (K k : ℕ), 0 < r → r*L^K ≤ s →
      (∀ x ∈ frontier D, x ∈ B → x ∉ E → x ∈ U → HoleScales U x a r L K) →
      (∀ x ∈ B, x ∉ E → closedBall x s ⊆ B) →
    ∀ (m δ : ENNReal), harmonicMeasure D p E ≤ δ →
      (∀ T : Finset (Grid n), T.card ≤ k*3^n → harmonicMeasure D p (B ∩ cellEvent s T) ≤ m) →
      (∀ S : Finset (Grid n), S.card ≤ k →
        harmonicMeasure U p (B ∩ cellEvent s S) ≤ m+δ+q^K) ∧
      harmonicMeasure D p B ≤ harmonicMeasure U p B + δ + q^K := by
  obtain ⟨L,hL,q,hq,hq',h⟩ := corkscrew_root_transfer_of_ae_finite hn ha
  refine ⟨L,hL,q,hq,hq',?_⟩
  intro D U p hD hU hsub hp hb
  exact h D U p hD hU hsub hp (finiteExits_of_bounded hn hb)

/-- The scale error from the preceding theorem vanishes when the available
number of corkscrew scales tends to infinity. Uniformity is with respect
to the lists and their (possibly growing) permitted cardinality. -/
theorem moving_lists_vanish {I : Type*} (A : ℕ → Finset I → ENNReal) (k K : ℕ → ℕ)
    (m δ : ℕ → ENNReal) {q : ENNReal} (hq : q < 1) (hK : Tendsto K atTop atTop)
    (hm : Tendsto m atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j (S : Finset I), S.card ≤ k j → A j S ≤ m j + δ j + q^(K j))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → A j S < ε := by
  have hpow := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp hK
  have h := ((hm.add hδ).add hpow).eventually_lt_const (show (0 : ENNReal)+0+0 < ε by simpa using hε)
  filter_upwards [h] with j hj S hS
  exact (hb j S hS).trans_lt hj

/-- The concrete coarse-to-fine ratio in G26 accommodates arbitrarily many
shells even when their uniform growth factor is very large. -/
theorem coarse_shell_count (L : ℝ) (hL : 1 < L) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ m, L^(K m) ≤ (8 : ℝ)^m.sqrt := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt L (show (1 : ℝ) < 8 by norm_num)
  have hpos : N ≠ 0 := by
    rintro rfl
    simp at hN
    linarith
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop (b*b)).mono fun _ h => Nat.le_sqrt.mpr h
  refine ⟨fun m => m.sqrt / N, (Nat.tendsto_div_const_atTop hpos).comp hsqrt,?_⟩
  intro m
  calc
    L^(m.sqrt/N) ≤ ((8 : ℝ)^N)^(m.sqrt/N) := pow_le_pow_left₀ (by linarith) hN.le _
    _ = (8 : ℝ)^((m.sqrt/N)*N) := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ (8 : ℝ)^m.sqrt := pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)

/-- A positive amount of retained mass and vanishing seam and displacement
errors suffice for normalized, uniform moving-list concentration. -/
theorem normalized_lists_vanish_eventually {I : Type*} (A : ℕ → Finset I → ENNReal)
    (k : ℕ → ℕ) (old new err bound : ℕ → ENNReal) {c : ℝ≥0} (hc : 0 < c)
    (hmass : ∀ j, (c : ENNReal) ≤ old j)
    (hret : ∀ᶠ j in atTop, old j ≤ new j + err j)
    (herr : Tendsto err atTop (𝓝 0)) (hbound : Tendsto bound atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → A j S ≤ bound j)
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → A j S / new j < ε := by
  let b : ℝ≥0 := c/2
  have hbpos : 0 < b := by dsimp [b]; positivity
  have htwo : (b : ENNReal) + b = c := by
    rw [← ENNReal.coe_add]
    congr 1
    dsimp [b]
    exact add_halves c
  have hb0 : (b : ENNReal) ≠ 0 := by exact_mod_cast hbpos.ne'
  have hsmall := herr.eventually_lt_const (show (0 : ENNReal) < b by exact_mod_cast hbpos)
  have hratio : Tendsto (fun j => bound j / (b : ENNReal)) atTop (𝓝 0) := by
    simpa [hb0] using ENNReal.Tendsto.div_const hbound (Or.inr hb0)
  filter_upwards [hsmall, hratio.eventually_lt_const hε, hret, hb] with j hj he hret' hb' S hS
  have hl : (b : ENNReal) ≤ new j := by
    by_contra! hh
    have ht : new j + err j < (b : ENNReal) + b := by gcongr
    exact (not_lt_of_ge ((hmass j).trans hret')) (ht.trans_eq htwo)
  apply lt_of_le_of_lt _ he
  gcongr
  exact hb' S hS

theorem normalized_lists_vanish {I : Type*} (A : ℕ → Finset I → ENNReal)
    (k : ℕ → ℕ) (old new err bound : ℕ → ENNReal) {c : ℝ≥0} (hc : 0 < c)
    (hmass : ∀ j, (c : ENNReal) ≤ old j) (hret : ∀ j, old j ≤ new j + err j)
    (herr : Tendsto err atTop (𝓝 0)) (hbound : Tendsto bound atTop (𝓝 0))
    (hb : ∀ j (S : Finset I), S.card ≤ k j → A j S ≤ bound j)
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → A j S / new j < ε :=
  normalized_lists_vanish_eventually A k old new err bound hc hmass
    (Eventually.of_forall hret) herr hbound (Eventually.of_forall hb) hε

end ABG5
