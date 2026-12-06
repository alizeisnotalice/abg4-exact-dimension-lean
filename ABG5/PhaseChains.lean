module

public import ABG5.CapAnchors
public import Harmonic.VaryingDomains
public import Harmonic.InteriorHarnack
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ABG5

open Set Metric Harmonic MeasureTheory
open scoped Topology ENNReal

section LocalComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directed comparison on a test ball. The companion can lie outside the
test ball. -/
def phaseNearOn (U V B : Set E) (error : ℝ) : Prop :=
  ∀ x ∈ B, x ∈ U → ∃ y ∈ V, dist x y ≤ error

/-- Bilateral comparison of both closed phases of two open domains. -/
structure BilateralPhaseComparison (D V B : Set E) (error : ℝ) : Prop where
  fluid : phaseNearOn (closure D) (closure V) B error
  fluid_rev : phaseNearOn (closure V) (closure D) B error
  solid : phaseNearOn Dᶜ Vᶜ B error
  solid_rev : phaseNearOn Vᶜ Dᶜ B error

/-- The ball and speed estimates of an arclength-parameterized uniform
curve after its parameter interval is rescaled to `[0,1]`. -/
def UniformPhaseCurves (U : Set E) (K : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ path : ℝ → E,
    path 0 = x ∧ path 1 = y ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (path s) (path t) ≤ K * dist x y * |s-t|) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ball (path t) (min t (1-t) * dist x y / K) ⊆ U

/-- Both quantitative phase balls are contained in their testing ball. -/
def TwoSidedPhaseBalls (D : Set E) (aperture : ℝ) : Prop :=
  ∀ z ∈ frontier D, ∀ r > 0, ∃ x y,
    ball x (aperture*r) ⊆ D ∩ ball z r ∧
    ball y (aperture*r) ⊆ (closure D)ᶜ ∩ ball z r

/-- The comparison model has uniform curves in each open phase and
two-sided corkscrew balls at the stated aperture. -/
structure UniformPhaseModel (V : Set E) (K : ℝ) : Prop where
  isOpen : IsOpen V
  fluid : UniformPhaseCurves V K
  exterior : UniformPhaseCurves (closure V)ᶜ K
  corkscrews : TwoSidedPhaseBalls V (1/K)

/-- A finite overlapping chain of equal-radius balls. Four times each
ball's radius is still inside the tested phase. -/
def ClearedBallChain (U : Set E) (x y : E) (s : ℝ) (N : ℕ) : Prop :=
  ∃ center : ℕ → E, center 0 = x ∧ center N = y ∧
    (∀ i < N, dist (center i) (center (i+1)) ≤ s) ∧
    ∀ i ≤ N, ball (center i) (4*s) ⊆ U

omit [NormedSpace ℝ E] in
private theorem shrink_ball_across_complement {U V B : Set E} {c : E} {r δ : ℝ}
    (hnear : phaseNearOn Uᶜ Vᶜ B δ) (hV : ball c r ⊆ V)
    (hB : ball c (r-δ) ⊆ B) :
    ball c (r-δ) ⊆ U := by
  intro p hp
  by_contra hup
  obtain ⟨q, hq, hpq⟩ := hnear p (hB hp) hup
  have hpc : dist p c < r-δ := hp
  exact hq (hV (show dist q c < r by linarith [dist_triangle q p c, dist_comm q p]))

private theorem frontier_of_closed_phase_points {V : Set E} (hV : IsOpen V)
    {x y z : E} {r : ℝ} (hx : x ∈ closure V) (hy : y ∈ Vᶜ)
    (hxz : x ∈ closedBall z r) (hyz : y ∈ closedBall z r) :
    ∃ w ∈ frontier V, w ∈ closedBall z r := by
  have heq : frontier V = closure V \ V := by rw [frontier, hV.interior_eq]
  by_cases hxi : x ∈ V
  · by_cases hyf : y ∈ frontier V
    · exact ⟨y, hyf, hyz⟩
    have hyi : y ∈ interior Vᶜ := by
      have hnot : y ∉ closure V := by
        intro hy'
        exact hyf (heq ▸ ⟨hy', hy⟩)
      rwa [interior_compl]
    have hxi' : x ∈ interior V := by rwa [hV.interior_eq]
    by_contra! h
    have hc : segment ℝ x y ⊆ closedBall z r := (convex_closedBall z r).segment_subset hxz hyz
    have hcover : segment ℝ x y ⊆ interior V ∪ interior Vᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact fun p hp hpf => h p hpf (hc hp)
    obtain ⟨p, _, hp₁, hp₂⟩ := (convex_segment x y (𝕜 := ℝ)).isPreconnected
      _ _ isOpen_interior isOpen_interior hcover
      ⟨x, left_mem_segment ℝ x y, hxi'⟩ ⟨y, right_mem_segment ℝ x y, hyi⟩
    exact interior_subset hp₂ (interior_subset hp₁)
  · exact ⟨x, heq ▸ ⟨hx, hxi⟩, hxz⟩

/-- Local phase comparison transfers both corkscrews, including a ball
in the strict open exterior. The proof finds a model boundary point near
the actual center before using the model's two phase balls. -/
theorem twoSidedPhaseBalls_of_local_comparison {D : Set E} (hD : IsOpen D)
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(4*K))
    (hcmp : ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set E,
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r)) :
    TwoSidedPhaseBalls D (1/(4*K)) := by
  intro z hz r hr
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨V, hV, hc⟩ := hcmp z hz r hr
  have hzb : z ∈ ball z (M*r) := mem_ball_self (mul_pos (zero_lt_one.trans_le hM) hr)
  have hzD : z ∈ Dᶜ := by
    change z ∉ D
    exact fun hv => hz.2 (by rwa [hD.interior_eq])
  obtain ⟨u, hu, hzu⟩ := hc.fluid z hzb (frontier_subset_closure hz)
  obtain ⟨v, hv, hzv⟩ := hc.solid z hzb hzD
  obtain ⟨w, hw, hwz⟩ := frontier_of_closed_phase_points hV.isOpen hu hv
    (show dist u z ≤ ε*r by rwa [dist_comm]) (show dist v z ≤ ε*r by rwa [dist_comm])
  obtain ⟨p, q, hp, hq⟩ := hV.corkscrews w hw (r/2) (half_pos hr)
  have hsmall : (1/(4*K))*r ≤ (1/K)*(r/2) - ε*r := by
    have hm := mul_le_mul_of_nonneg_right hεK hr.le
    have he : (1/K)*(r/2) = 2*((1/(4*K))*r) := by ring
    linarith
  have hdec : 0 ≤ ε*r := mul_nonneg hε hr.le
  have hvz : ball w (r/2) ⊆ ball z r := by
    apply ball_subset_ball'
    have hδ : ε ≤ 1/4 := hεK.trans (by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
      linarith)
    have hh : dist w z ≤ ε*r := hwz
    linarith [mul_le_mul_of_nonneg_right hδ hr.le]
  have hcap : ball z r ⊆ ball z (M*r) :=
    ball_subset_ball (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hr.le)
  have radiusTransfer {a : E} {U W : Set E}
      (hball : ball a ((1/K)*(r/2)) ⊆ W ∩ ball w (r/2))
      (hnear : phaseNearOn Uᶜ Wᶜ (ball z (M*r)) (ε*r)) :
      ball a ((1/(4*K))*r) ⊆ U ∩ ball z r := by
    have hshrink : ball a ((1/K)*(r/2)-ε*r) ⊆ ball a ((1/K)*(r/2)) :=
      ball_subset_ball (by linarith)
    have houter := hshrink.trans (hball.trans (inter_subset_right.trans hvz))
    exact (ball_subset_ball hsmall).trans
      (subset_inter (shrink_ball_across_complement hnear (hball.trans inter_subset_left)
        (houter.trans hcap)) houter)
  refine ⟨p, q, radiusTransfer hp hc.solid, radiusTransfer hq ?_⟩
  simpa only [compl_compl] using hc.fluid

/-- The strict exterior corkscrews produced by phase comparison imply the
existing small-scale exterior corkscrew hypothesis for exit continuity. -/
theorem hasExteriorCorkscrews_of_twoSidedPhaseBalls {n : ℕ} {D : Set (Ambient n)}
    {a : ℝ} (ha : 0 < a) (h : TwoSidedPhaseBalls D a) : HasExteriorCorkscrews D := by
  refine ⟨a, ha, ?_⟩
  intro z hz
  refine ⟨1, zero_lt_one, ?_⟩
  intro r hr _
  obtain ⟨_, q, _, hq⟩ := h z hz r hr
  exact ⟨q, ((hq (mem_ball_self (mul_pos ha hr))).2 : dist q z < r).le,
    hq.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))⟩

omit [NormedSpace ℝ E] in
/-- With strict exterior corkscrews, the actual fluid and its strict
exterior have exactly the same boundary. -/
theorem frontier_exterior_of_twoSidedPhaseBalls {D : Set E} (hD : IsOpen D)
    {a : ℝ} (ha : 0 < a) (h : TwoSidedPhaseBalls D a) :
    frontier (closure D)ᶜ = frontier D := by
  have hreg : closure ((closure D)ᶜ) = Dᶜ := by
    refine subset_antisymm (closure_minimal (compl_subset_compl.mpr subset_closure)
      hD.isClosed_compl) ?_
    intro x hx
    by_cases hxc : x ∈ closure D
    · have hxf : x ∈ frontier D := by
        rw [frontier, hD.interior_eq]
        exact ⟨hxc, hx⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨_, q, _, hq⟩ := h x hxf ε hε
      have hh := hq (mem_ball_self (mul_pos ha hε))
      exact ⟨q, hh.1, by simpa only [dist_comm] using (show dist q x < ε from hh.2)⟩
    · exact subset_closure hxc
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure,
    compl_compl, closure_closure, hreg, hD.isClosed_compl.closure_eq, inter_comm]

omit [NormedSpace ℝ E] in
private theorem uniform_curve_clearance {V : Set E} {x y : E} {path : ℝ → E}
    {K r : ℝ} (hK : 1 ≤ K) (hr : 0 < r)
    (hx : ball x (r/2) ⊆ V) (hy : ball y (r/2) ⊆ V)
    (hp₀ : path 0 = x) (hp₁ : path 1 = y)
    (hpL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (path s) (path t) ≤ K * dist x y * |s-t|)
    (hpB : ∀ t ∈ Icc (0 : ℝ) 1, ball (path t) (min t (1-t) * dist x y / K) ⊆ V)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ball (path t) (r/(4*K^2)) ⊆ V := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hKsq : 1 ≤ K^2 := by nlinarith
  have hsmall : r/(4*K^2) ≤ r/4 := by
    apply div_le_div_of_nonneg_left hr.le (by norm_num : (0:ℝ) < 4)
    linarith
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpx := hpL t ht 0 hzero
  have hpy := hpL t ht 1 hone
  rw [hp₀, sub_zero, abs_of_nonneg ht.1] at hpx
  rw [hp₁, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hpy
  by_cases ht₀ : K * dist x y * t ≤ r/4
  · exact (ball_subset_ball' (show r/(4*K^2)+dist (path t) x ≤ r/2 by linarith)).trans hx
  by_cases ht₁ : K * dist x y * (1-t) ≤ r/4
  · exact (ball_subset_ball' (show r/(4*K^2)+dist (path t) y ≤ r/2 by linarith)).trans hy
  refine (ball_subset_ball ?_).trans (hpB t ht)
  apply (le_div_iff₀ hK₀).mpr
  have hrK : r/(4*K^2)*K = (r/4)/K := by field_simp
  rw [hrK]
  rcases le_total t (1-t) with h | h
  · rw [min_eq_left h]
    exact (div_le_iff₀ hK₀).mpr (by linarith [show t * dist x y * K = K * dist x y * t by ring])
  · rw [min_eq_right h]
    exact (div_le_iff₀ hK₀).mpr
      (by linarith [show (1-t) * dist x y * K = K * dist x y * (1-t) by ring])

omit [NormedSpace ℝ E] in
/-- At a prescribed endpoint-to-clearance ratio, local bilateral
comparison transfers an overlapping bounded-length chain. The transfer
requires closed-complement information in both directions. -/
theorem clearedBallChain_of_local_comparison {U V : Set E} {x y z : E}
    {A K M ε r : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (hM : (K+3)*A ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) (hr : 0 < r)
    (hx : ball x r ⊆ U) (hy : ball y r ⊆ U)
    (hxz : dist x z ≤ A*r) (hxy : dist x y ≤ A*r)
    (hnear : phaseNearOn Uᶜ Vᶜ (ball z (M*r)) (ε*r))
    (hrev : phaseNearOn Vᶜ Uᶜ (ball z (M*r)) (ε*r))
    (hcurve : UniformPhaseCurves V K) {N : ℕ} (hN : 32*K^3*A ≤ (N : ℝ)) :
    ClearedBallChain U x y (r/(32*K^2)) N := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hKsq : 1 ≤ K^2 := by nlinarith
  have hAr : r ≤ A*r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hr.le
  have hKAt : 4*A ≤ M := (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ K+3) hA₀.le).trans hM
  have hMr : (K+3)*A*r ≤ M*r := mul_le_mul_of_nonneg_right hM hr.le
  have hεhalf : ε ≤ 1/2 := hεK.trans (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 16*K^2))
  have hεr := mul_le_mul_of_nonneg_right hεhalf hr.le
  have hyz : dist y z ≤ 2*A*r := by linarith [dist_triangle y x z, dist_comm y x]
  have hEndpoint {p : E} (hp : ball p r ⊆ U) (hpz : dist p z ≤ 2*A*r) :
      ball p (r/2) ⊆ V := by
    have hpB : ball p (r-ε*r) ⊆ ball z (M*r) := by
      apply ball_subset_ball'
      linarith [mul_nonneg hε hr.le, mul_le_mul_of_nonneg_right hKAt hr.le]
    exact (ball_subset_ball (by linarith : r/2 ≤ r-ε*r)).trans
      (shrink_ball_across_complement hrev hp hpB)
  have hxV := hEndpoint hx (hxz.trans (by linarith [mul_nonneg hA₀.le hr.le]))
  have hyV := hEndpoint hy hyz
  obtain ⟨p, hp₀, hp₁, hpL, hpB⟩ :=
    hcurve x (hxV (mem_ball_self (half_pos hr))) y (hyV (mem_ball_self (half_pos hr)))
  let s := r/(32*K^2)
  let q := r/(4*K^2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hqle : q ≤ r := by
    dsimp [q]
    exact (div_le_iff₀ (by positivity : 0 < 4*K^2)).mpr
      (le_mul_of_one_le_right hr.le (by linarith))
  have hqs : 4*s ≤ q-ε*r := by
    have hm := mul_le_mul_of_nonneg_right hεK hr.le
    have hdiff : q - 4*s = (1/(8*K^2))*r := by dsimp [q,s]; ring
    have hrec : (1/(16*K^2))*r ≤ (1/(8*K^2))*r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hPhase (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ball (p t) (4*s) ⊆ U := by
    have hx' : dist (p t) x ≤ K*dist x y := by
      have hd := hpL t ht 0 ⟨le_rfl, zero_le_one⟩
      rw [hp₀, sub_zero, abs_of_nonneg ht.1] at hd
      exact hd.trans (mul_le_of_le_one_right (mul_nonneg hK₀.le dist_nonneg) ht.2)
    have hz' : dist (p t) z ≤ (K+1)*A*r := by
      have hh := mul_le_mul_of_nonneg_left hxy hK₀.le
      linarith [dist_triangle (p t) x z]
    have hball : ball (p t) (q-ε*r) ⊆ ball z (M*r) := by
      apply ball_subset_ball'
      linarith [mul_nonneg hε hr.le]
    exact (ball_subset_ball hqs).trans
      (shrink_ball_across_complement hnear
        (uniform_curve_clearance hK hr hxV hyV hp₀ hp₁ hpL hpB ht) hball)
  let t (i : ℕ) := (i : ℝ)/(N : ℝ)
  have hN₀ : (0 : ℝ) < N := (by positivity : 0 < 32*K^3*A).trans_le hN
  have ht (i : ℕ) (hi : i ≤ N) : t i ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN₀.le,
      (div_le_iff₀ hN₀).mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hi : (i:ℝ) ≤ N))⟩
  refine ⟨fun i => p (t i), by simpa [t] using hp₀,
    by simpa [t, hN₀.ne'] using hp₁, ?_, fun i hi => hPhase _ (ht i hi)⟩
  intro i hi
  have hdiff : |t i - t (i+1)| = 1/(N:ℝ) := by
    have he : t i - t (i+1) = -(1/(N:ℝ)) := by
      dsimp [t]
      push_cast
      ring
    rw [he, abs_neg, abs_of_pos (one_div_pos.mpr hN₀)]
  have hLip := hpL (t i) (ht i hi.le) (t (i+1)) (ht (i+1) (Nat.succ_le_of_lt hi))
  rw [hdiff] at hLip
  refine hLip.trans ?_
  rw [mul_one_div]
  apply (div_le_iff₀ hN₀).mpr
  calc
    K*dist x y ≤ K*(A*r) := mul_le_mul_of_nonneg_left hxy hK₀.le
    _ = s * (32*K^3*A) := by dsimp [s]; field_simp
    _ ≤ s*(N:ℝ) := mul_le_mul_of_nonneg_left hN hs.le

omit [NormedSpace ℝ E] in
/-- At any chosen bounded ratio, models on the stated comparison radius
give the same quantitative chain test for the fluid or the exterior. -/
theorem two_phase_clearedBallChain_of_local_models {D : Set E}
    {A K M ε : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (hM : (K+3)*A ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hcmp : ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set E,
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r)) :
    ∃ N : ℕ, ∀ z ∈ frontier D, ∀ r > 0, ∀ x y : E,
      dist x z ≤ A*r → dist x y ≤ A*r →
      (ball x r ⊆ D → ball y r ⊆ D → ClearedBallChain D x y (r/(32*K^2)) N) ∧
      (ball x r ⊆ (closure D)ᶜ → ball y r ⊆ (closure D)ᶜ →
        ClearedBallChain (closure D)ᶜ x y (r/(32*K^2)) N) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (32*K^3*A)
  refine ⟨N, ?_⟩
  intro z hz r hr x y hxz hxy
  obtain ⟨V, hv, hc⟩ := hcmp z hz r hr
  constructor
  · intro hx hy
    exact clearedBallChain_of_local_comparison hA hK hM hε hεK hr hx hy hxz hxy
      hc.solid hc.solid_rev hv.fluid hN
  · intro hx hy
    exact clearedBallChain_of_local_comparison hA hK hM hε hεK hr hx hy hxz hxy
      (by simpa only [compl_compl] using hc.fluid)
      (by simpa only [compl_compl] using hc.fluid_rev) hv.exterior hN

omit [NormedSpace ℝ E] in
theorem ClearedBallChain.trans {U : Set E} {x y z : E} {s : ℝ} {N M : ℕ}
    (h₁ : ClearedBallChain U x y s N) (h₂ : ClearedBallChain U y z s M) :
    ClearedBallChain U x z s (N+M) := by
  obtain ⟨f, hf₀, hfN, hfstep, hfball⟩ := h₁
  obtain ⟨g, hg₀, hgM, hgstep, hgball⟩ := h₂
  let center (i : ℕ) := if i ≤ N then f i else g (i-N)
  refine ⟨center, by simp [center, hf₀], ?_, ?_, ?_⟩
  · by_cases hM : M = 0
    · subst M
      simpa [center, hfN] using hg₀.symm.trans hgM
    · have hh : ¬ N+M ≤ N := by omega
      simp [center, hh, hgM]
  · intro i hi
    by_cases hN : i < N
    · simpa [center, hN.le, Nat.succ_le_of_lt hN] using hfstep i hN
    by_cases hEq : i = N
    · subst i
      have hM : 0 < M := by omega
      have hne : ¬ N+1 ≤ N := by omega
      have he : N+1-N = 1 := by omega
      simpa [center, hne, he, hfN, hg₀] using hgstep 0 hM
    · have h₀ : ¬ i ≤ N := by omega
      have h₁ : ¬ i+1 ≤ N := by omega
      have hsub : i+1-N = (i-N)+1 := by omega
      simpa [center, h₀, h₁, hsub] using hgstep (i-N) (by omega : i-N < M)
  · intro i hi
    by_cases hN : i ≤ N
    · simpa [center, hN] using hfball i hN
    · simpa [center, hN] using hgball (i-N) (by omega : i-N ≤ M)

-- Changes of radius are needed when successive corkscrews lie at different scales.
def VariableClearedBallChain (U : Set E) (x y : E) (N : ℕ) : Prop :=
  ∃ (center : ℕ → E) (radius : ℕ → ℝ), center 0 = x ∧ center N = y ∧
    ∀ i < N, 0 < radius i ∧ dist (center i) (center (i+1)) ≤ radius i ∧
      ball (center i) (4*radius i) ⊆ U ∧ ball (center (i+1)) (4*radius i) ⊆ U

omit [NormedSpace ℝ E] in
theorem ClearedBallChain.variable {U : Set E} {x y : E} {s : ℝ} {N : ℕ}
    (hs : 0 < s) (h : ClearedBallChain U x y s N) : VariableClearedBallChain U x y N := by
  obtain ⟨f, h₀, hN, hstep, hball⟩ := h
  exact ⟨f, fun _ => s, h₀, hN, fun i hi =>
    ⟨hs, hstep i hi, hball i hi.le, hball (i+1) (Nat.succ_le_of_lt hi)⟩⟩

omit [NormedSpace ℝ E] in
theorem VariableClearedBallChain.trans {U : Set E} {x y z : E} {N M : ℕ}
    (h₁ : VariableClearedBallChain U x y N) (h₂ : VariableClearedBallChain U y z M) :
    VariableClearedBallChain U x z (N+M) := by
  obtain ⟨f, r, hf₀, hfN, hf⟩ := h₁
  obtain ⟨g, s, hg₀, hgM, hg⟩ := h₂
  let center (i : ℕ) := if i ≤ N then f i else g (i-N)
  let radius (i : ℕ) := if i < N then r i else s (i-N)
  refine ⟨center, radius, by simp [center, hf₀], ?_, ?_⟩
  · by_cases hM : M = 0
    · subst M
      simpa [center, hfN] using hg₀.symm.trans hgM
    · have hh : ¬ N+M ≤ N := by omega
      simp [center, hh, hgM]
  · intro i hi
    by_cases hN : i < N
    · simpa [center, radius, hN, hN.le, Nat.succ_le_of_lt hN] using hf i hN
    by_cases hEq : i = N
    · subst i
      have hM : 0 < M := by omega
      have hne : ¬ N+1 ≤ N := by omega
      have he : N+1-N = 1 := by omega
      simpa [center, radius, hne, he, hfN, hg₀] using hg 0 hM
    · have h₀ : ¬ i ≤ N := by omega
      have h₁ : ¬ i+1 ≤ N := by omega
      have hsub : i+1-N = (i-N)+1 := by omega
      simpa [center, radius, hN, h₀, h₁, hsub] using hg (i-N) (by omega : i-N < M)

/-- The same local chain test is used at every scale. -/
def BoundedPhaseChainTest (U S : Set E) (A aperture : ℝ) (N : ℕ) : Prop :=
  ∀ z ∈ S, ∀ r > 0, ∀ x y : E, dist x z ≤ A*r → dist x y ≤ A*r →
    ball x r ⊆ U → ball y r ⊆ U → ClearedBallChain U x y (aperture*r) N

omit [NormedSpace ℝ E] in
/-- Starting from a boundary anchor at the endpoint's clearance scale,
the corkscrew balls at dyadic radii form a finite chain in either
direction. The same fixed-ratio test handles every step. -/
theorem dyadic_corkscrew_chain {U S : Set E}
    {A a aperture : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a)
    (hap : 0 < aperture) {N : ℕ} (hchain : BoundedPhaseChainTest U S A aperture N)
    (hcork : ∀ z ∈ S, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ U)
    {x z : E} (hz : z ∈ S) {ρ : ℝ} (hρ : 0 < ρ)
    (hxz : dist x z ≤ ρ) (hx : ball x ρ ⊆ U) (j : ℕ) :
    ∃ p : E, dist p z ≤ (2:ℝ)^j*ρ ∧ ball p (a*((2:ℝ)^j*ρ)) ⊆ U ∧
      VariableClearedBallChain U x p (N*(j+1)) ∧
      VariableClearedBallChain U p x (N*(j+1)) := by
  let scale (i : ℕ) := (2:ℝ)^i*ρ
  have hscale (i : ℕ) : 0 < scale i := mul_pos (pow_pos (by norm_num) _) hρ
  have hstepScale (i : ℕ) : scale (i+1) = 2*scale i := by
    dsimp [scale]
    rw [pow_succ']
    ring
  choose p hp hpball using fun i => hcork z hz (scale i) (hscale i)
  have hmul (r : ℝ) (hr : 0 ≤ r) : 8*r ≤ A*(a*r) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hA hr
  have hp₀ : dist (p 0) z ≤ ρ := by simpa [scale] using hp 0
  have hb₀ : ball (p 0) (a*ρ) ⊆ U := by simpa [scale] using hpball 0
  have hxa : ball x (a*ρ) ⊆ U :=
    (ball_subset_ball (mul_le_of_le_one_left hρ.le ha₁)).trans hx
  have hd₀ : dist x (p 0) ≤ A*(a*ρ) := by
    linarith [dist_triangle x z (p 0), dist_comm z (p 0), hmul ρ hρ.le]
  have hstart : VariableClearedBallChain U x (p 0) N ∧ VariableClearedBallChain U (p 0) x N := by
    have hr := mul_pos ha hρ
    have hδ := mul_pos hap hr
    refine ⟨ClearedBallChain.variable hδ
        (hchain z hz (a*ρ) hr x (p 0) (by linarith [hmul ρ hρ.le]) hd₀ hxa hb₀),
      ClearedBallChain.variable hδ
        (hchain z hz (a*ρ) hr (p 0) x (by linarith [hmul ρ hρ.le]) ?_ hb₀ hxa)⟩
    rwa [dist_comm]
  have hlinks (i : ℕ) :
      VariableClearedBallChain U (p i) (p (i+1)) N ∧
        VariableClearedBallChain U (p (i+1)) (p i) N := by
    have hi := (hscale i).le
    have hi' : dist (p (i+1)) z ≤ 2*scale i := (hstepScale i) ▸ hp (i+1)
    have hdist : dist (p i) (p (i+1)) ≤ A*(a*scale i) := by
      linarith [hp i, hmul (scale i) hi, dist_triangle (p i) z (p (i+1)),
        dist_comm z (p (i+1))]
    have hball : ball (p (i+1)) (a*scale i) ⊆ U := by
      refine (ball_subset_ball ?_).trans (hpball (i+1))
      rw [hstepScale]
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have hr := mul_pos ha (hscale i)
    have hδ := mul_pos hap hr
    refine ⟨ClearedBallChain.variable hδ (hchain z hz _ hr _ _
          (by linarith [hmul (scale i) hi, hp i]) hdist (hpball i) hball),
      ClearedBallChain.variable hδ (hchain z hz _ hr _ _
        (by linarith [hmul (scale i) hi]) ?_ hball (hpball i))⟩
    rwa [dist_comm]
  have hAll (i : ℕ) : VariableClearedBallChain U x (p i) (N*(i+1)) ∧
      VariableClearedBallChain U (p i) x (N*(i+1)) := by
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      rw [Nat.mul_succ]
      have he : N*(i+1)+N = N+N*(i+1) := Nat.add_comm _ _
      exact ⟨ih.1.trans (hlinks i).1, he.symm ▸ (hlinks i).2.trans ih.2⟩
  exact ⟨p j, hp j, hpball j, (hAll j).1, (hAll j).2⟩

private theorem nearest_frontier [ProperSpace E] {U : Set E} (hU : IsOpen U)
    (hne : Uᶜ.Nonempty) {x : E} (hx : x ∈ U) :
    ∃ z ∈ frontier U, dist x z = infDist x Uᶜ := by
  obtain ⟨p, hp, hdist⟩ := exists_mem_closure_infDist_eq_dist hne x
  rw [hU.isClosed_compl.closure_eq] at hp
  obtain ⟨z, hz, hnear⟩ := frontier_of_closed_phase_points hU (subset_closure hx) hp
    (show dist x x ≤ dist x p by simp) (show dist p x ≤ dist x p by rw [dist_comm])
  have hzc : z ∈ Uᶜ := fun h => hz.2 (by rwa [hU.interior_eq])
  refine ⟨z, hz, le_antisymm ?_ (infDist_le_dist_of_mem hzc)⟩
  rw [hdist, dist_comm x z]
  exact hnear

omit [NormedSpace ℝ E] in
private theorem ball_infDist_compl {U : Set E} {x : E} : ball x (infDist x Uᶜ) ⊆ U := by
  intro p hp
  by_contra hpU
  have hd : dist p x < infDist x Uᶜ := hp
  rw [dist_comm] at hd
  exact hd.not_ge (infDist_le_dist_of_mem hpU)

omit [NormedSpace ℝ E] in
/-- The variable chain can be normalized to balls of radius exactly half
the distance from their center to the complement. Consecutive centers
are contained in both balls, and every doubled ball lies in the phase. -/
theorem VariableClearedBallChain.clearance_normalized {U : Set E}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {x y : E} (hx : x ∈ U) {N : ℕ}
    (h : VariableClearedBallChain U x y N) :
    ∃ center : ℕ → E, center 0 = x ∧ center N = y ∧
      (∀ i ≤ N, 0 < infDist (center i) Uᶜ ∧
        ball (center i) (infDist (center i) Uᶜ) ⊆ U) ∧
      ∀ i < N, center (i+1) ∈ ball (center i) (infDist (center i) Uᶜ/2) ∧
        center i ∈ ball (center (i+1)) (infDist (center (i+1)) Uᶜ/2) := by
  obtain ⟨f, r, hf₀, hfN, hf⟩ := h
  have hcenter (i : ℕ) (hi : i ≤ N) : f i ∈ U := by
    cases i with
    | zero => simpa only [hf₀] using hx
    | succ i =>
      have hn : i < N := by omega
      exact (hf i hn).2.2.2 (mem_ball_self (mul_pos (by norm_num) (hf i hn).1))
  have hclear {c : E} {s : ℝ} (hb : ball c s ⊆ U) : s ≤ infDist c Uᶜ := by
    apply (Metric.le_infDist hne).mpr
    intro v hv
    exact le_of_not_gt (fun h => hv (hb (show dist v c < s by rwa [dist_comm])))
  refine ⟨f, hf₀, hfN, ?_, ?_⟩
  · intro i hi
    exact ⟨(hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hcenter i hi),
      ball_infDist_compl⟩
  · intro i hi
    obtain ⟨hr, hd, h₁, h₂⟩ := hf i hi
    have hc₁ := hclear h₁
    have hc₂ := hclear h₂
    exact ⟨show dist (f (i+1)) (f i) < infDist (f i) Uᶜ/2 by rw [dist_comm]; linarith,
      show dist (f i) (f (i+1)) < infDist (f (i+1)) Uᶜ/2 by linarith⟩

/-- A single fixed-ratio chain test, together with corkscrews, gives the
interior Harnack-chain test at every requested separation ratio. The
number of links is controlled by any dyadic level exceeding eight times
the ratio.
The proof ascends dyadic corkscrews at the two endpoint anchors. -/
theorem variable_chains_of_bounded_phase_test_with_budget [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {A a aperture : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a) (hap : 0 < aperture) {N : ℕ}
    (hchain : BoundedPhaseChainTest U (frontier U) A aperture N)
    (hcork : ∀ z ∈ frontier U, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ U)
    (ratio : ℝ) {J : ℕ} (hJ : 8*ratio < (2:ℝ)^J) :
    ∀ r > 0, ∀ x y : E, ball x r ⊆ U → ball y r ⊆ U →
      dist x y ≤ ratio*r → ∃ m ≤ 1 + (N*(J+1)+N+N*(J+1)), VariableClearedBallChain U x y m := by
  intro r hr x y hx hy hxy
  by_cases hEquality : x = y
  · subst y
    exact ⟨0, Nat.zero_le _, ⟨fun _ => x, fun _ => 1, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hEquality
  let ρx := infDist x Uᶜ
  let ρy := infDist y Uᶜ
  obtain ⟨z₁, hz₁, hdist₁⟩ := nearest_frontier hU hne (hx (mem_ball_self hr))
  obtain ⟨z₂, hz₂, hdist₂⟩ := nearest_frontier hU hne (hy (mem_ball_self hr))
  have hρx : r ≤ ρx := by
    by_contra! h
    have hm : dist z₁ x < r := by rwa [dist_comm, hdist₁]
    exact hz₁.2 (by rw [hU.interior_eq]; exact hx hm)
  have hρy : r ≤ ρy := by
    by_contra! h
    have hm : dist z₂ y < r := by rwa [dist_comm, hdist₂]
    exact hz₂.2 (by rw [hU.interior_eq]; exact hy hm)
  by_cases hfar : 4*d ≤ ρx ∧ 4*d ≤ ρy
  · refine ⟨1, by omega, ?_⟩
    refine ⟨fun i => if i = 0 then x else y, fun _ => d, by simp, by simp, ?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    simp only [zero_add, one_ne_zero, ite_false]
    exact ⟨hd, le_rfl, (ball_subset_ball hfar.1).trans ball_infDist_compl,
      (ball_subset_ball hfar.2).trans ball_infDist_compl⟩
  have hL : |ρx-ρy| ≤ d := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (lipschitz_infDist_pt Uᶜ).dist_le_mul x y
  have hnear : ρx ≤ 5*d ∧ ρy ≤ 5*d := by
    have hbound₁ := (le_abs_self (ρx-ρy)).trans hL
    have hbound₂ := (neg_le_abs (ρx-ρy)).trans hL
    by_cases h : 4*d ≤ ρx
    · have hy' : ρy < 4*d := lt_of_not_ge (fun hy' => hfar ⟨h, hy'⟩)
      exact ⟨by linarith, by linarith⟩
    · have hx' := lt_of_not_ge h
      exact ⟨by linarith, by linarith⟩
  let R := 8*ratio*r
  have hRd : 8*d ≤ R := by linarith [mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 8)]
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 8*d) hRd
  have hJR : R < (2:ℝ)^J*r := mul_lt_mul_of_pos_right hJ hr
  have hdChoose (ρ : ℝ) (hρ₀ : r ≤ ρ) (hρ₁ : ρ ≤ 5*d) :
      ∃ j : ℕ, j ≤ J ∧ (2:ℝ)^j*ρ ≤ R ∧ R/2 < (2:ℝ)^j*ρ := by
    have hpos := hr.trans_le hρ₀
    have hρR : ρ ≤ R := by linarith
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hpos).mpr (by simpa using hρR)) (by norm_num : (1:ℝ) < 2)
    have hjR := (le_div_iff₀ hpos).mp hj
    have hjR' := (div_lt_iff₀ hpos).mp hj'
    refine ⟨j, ?_, hjR, ?_⟩
    · by_contra! h
      have hn : (2:ℝ)^J ≤ 2^j := pow_le_pow_right₀ (by norm_num) h.le
      exact hJR.not_ge ((mul_le_mul hn hρ₀ hr.le (by positivity)).trans hjR)
    · rw [pow_succ'] at hjR'
      linarith
  obtain ⟨i, hi, hiR, hiR'⟩ := hdChoose ρx hρx hnear.1
  obtain ⟨j, hj, hjR, hjR'⟩ := hdChoose ρy hρy hnear.2
  obtain ⟨p, hpz, hpball, hxp, _⟩ :=
    dyadic_corkscrew_chain ha ha₁ hA hap hchain hcork hz₁ (hr.trans_le hρx)
      (by rw [hdist₁]) ball_infDist_compl i
  obtain ⟨q, hqz, hqball, _, hqy⟩ :=
    dyadic_corkscrew_chain ha ha₁ hA hap hchain hcork hz₂ (hr.trans_le hρy)
      (by rw [hdist₂]) ball_infDist_compl j
  have hsep : dist p q ≤ 4*R := by
    have hzsep : dist z₁ z₂ ≤ ρx+d+ρy := by
      linarith [dist_triangle z₁ x z₂, dist_triangle x y z₂, dist_comm z₁ x]
    linarith [dist_triangle p z₁ q, dist_triangle z₁ z₂ q, dist_comm z₂ q, hnear.1, hnear.2]
  have hAstep : 4*R ≤ A*(a*(R/2)) := by
    have h := mul_le_mul_of_nonneg_right hA (half_pos hR).le
    linarith
  have hrstep : 0 < a*(R/2) := mul_pos ha (half_pos hR)
  have hpq : VariableClearedBallChain U p q N := by
    refine ClearedBallChain.variable (mul_pos hap hrstep) (hchain z₁ hz₁ _ hrstep p q
      (by linarith) (hsep.trans hAstep) ?_ ?_)
    · exact (ball_subset_ball (mul_le_mul_of_nonneg_left hiR'.le ha.le)).trans hpball
    · exact (ball_subset_ball (mul_le_mul_of_nonneg_left hjR'.le ha.le)).trans hqball
  refine ⟨N*(i+1)+N+N*(j+1), ?_, (hxp.trans hpq).trans hqy⟩
  have hcount : N*(i+1)+N+N*(j+1) ≤ N*(J+1)+N+N*(J+1) := by gcongr
  exact hcount.trans (by omega)

/-- A single fixed-ratio chain test, together with corkscrews, gives the
interior Harnack-chain test at every requested separation ratio. The
number of links is uniform in the domain and in the clearance scale.
The proof ascends dyadic corkscrews at the two endpoint anchors. -/
theorem variable_chains_of_bounded_phase_test [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {A a aperture : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a) (hap : 0 < aperture) {N : ℕ}
    (hchain : BoundedPhaseChainTest U (frontier U) A aperture N)
    (hcork : ∀ z ∈ frontier U, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ U)
    (ratio : ℝ) (_hratio : 1 ≤ ratio) :
    ∃ bound : ℕ, ∀ r > 0, ∀ x y : E, ball x r ⊆ U → ball y r ⊆ U →
      dist x y ≤ ratio*r → ∃ m ≤ bound, VariableClearedBallChain U x y m := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8*ratio) (by norm_num : (1:ℝ) < 2)
  exact ⟨_, variable_chains_of_bounded_phase_test_with_budget hU hne ha ha₁ hA hap
    hchain hcork ratio hJ⟩

/-- Two-sided local phase comparison at a single enlargement and error,
depending only on the model constant, gives both corkscrews and the
interior Harnack-chain test at every separation ratio in both phases. -/
theorem two_sided_phase_geometry_of_local_models [ProperSpace E] {D : Set E}
    (hD : IsOpen D) (hInside : D.Nonempty) (hOutside : (closure D)ᶜ.Nonempty)
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hcmp : ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set E,
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r)) :
    TwoSidedPhaseBalls D (1/(4*K)) ∧
    ∀ ratio ≥ (1:ℝ), ∃ bound : ℕ, ∀ r > 0, ∀ x y : E, dist x y ≤ ratio*r →
      (ball x r ⊆ D → ball y r ⊆ D → ∃ m ≤ bound, VariableClearedBallChain D x y m) ∧
      (ball x r ⊆ (closure D)ᶜ → ball y r ⊆ (closure D)ᶜ →
        ∃ m ≤ bound, VariableClearedBallChain (closure D)ᶜ x y m) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have haa : 0 < 1/(4*K) := by positivity
  have haa₁ : 1/(4*K) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have hA : 1 ≤ 32*K := by linarith
  have hMsmall : 1 ≤ M := by
    have h := mul_le_mul (by linarith : (1:ℝ) ≤ K+3) hA zero_le_one (by positivity)
    simpa only [one_mul] using h.trans hM
  have hεsmall : ε ≤ 1/(4*K) := hεK.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hballs := twoSidedPhaseBalls_of_local_comparison hD hK hMsmall hε hεsmall hcmp
  refine ⟨hballs, ?_⟩
  have hfrontier := frontier_exterior_of_twoSidedPhaseBalls hD haa hballs
  obtain ⟨N, hbounded⟩ := two_phase_clearedBallChain_of_local_models hA hK hM hε hεK hcmp
  have h8 : 8 ≤ (32*K)*(1/(4*K)) := by
    have he : (32*K)*(1/(4*K)) = 8 := by field_simp; norm_num
    rw [he]
  have hs : 0 < 1/(32*K^2) := by positivity
  have hEq (r : ℝ) : (1/(32*K^2))*r = r/(32*K^2) := by ring
  have hInteriorTest : BoundedPhaseChainTest D (frontier D) (32*K) (1/(32*K^2)) N := by
    intro z hz r hr x y hxz hxy hx hy
    rw [hEq]
    exact (hbounded z hz r hr x y hxz hxy).1 hx hy
  have hExteriorTest : BoundedPhaseChainTest (closure D)ᶜ (frontier (closure D)ᶜ)
      (32*K) (1/(32*K^2)) N := by
    intro z hz r hr x y hxz hxy hx hy
    rw [hEq]
    exact (hbounded z (hfrontier ▸ hz) r hr x y hxz hxy).2 hx hy
  have hInteriorBall : ∀ z ∈ frontier D, ∀ r > 0, ∃ p : E,
      dist p z ≤ r ∧ ball p ((1/(4*K))*r) ⊆ D := by
    intro z hz r hr
    obtain ⟨p, _, hp, _⟩ := hballs z hz r hr
    exact ⟨p, ((hp (mem_ball_self (mul_pos haa hr))).2 : dist p z < r).le,
      hp.trans inter_subset_left⟩
  have hExteriorBall : ∀ z ∈ frontier (closure D)ᶜ, ∀ r > 0, ∃ p : E,
      dist p z ≤ r ∧ ball p ((1/(4*K))*r) ⊆ (closure D)ᶜ := by
    intro z hz r hr
    obtain ⟨_, p, _, hp⟩ := hballs z (hfrontier ▸ hz) r hr
    exact ⟨p, ((hp (mem_ball_self (mul_pos haa hr))).2 : dist p z < r).le,
      hp.trans inter_subset_left⟩
  have hextOpen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hU₀ : Dᶜ.Nonempty := hOutside.mono (compl_subset_compl.mpr subset_closure)
  have hU₁ : ((closure D)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact hInside.mono subset_closure
  intro ratio hratio
  obtain ⟨m, hm⟩ := variable_chains_of_bounded_phase_test hD hU₀ haa haa₁ h8 hs
    hInteriorTest hInteriorBall ratio hratio
  obtain ⟨n, hn⟩ := variable_chains_of_bounded_phase_test hextOpen hU₁ haa haa₁ h8 hs
    hExteriorTest hExteriorBall ratio hratio
  refine ⟨max m n, ?_⟩
  intro r hr x y hxy
  constructor
  · intro hx hy
    obtain ⟨L, hL, hchain⟩ := hm r hr x y hx hy hxy
    exact ⟨L, hL.trans (le_max_left _ _), hchain⟩
  · intro hx hy
    obtain ⟨L, hL, hchain⟩ := hn r hr x y hx hy hxy
    exact ⟨L, hL.trans (le_max_right _ _), hchain⟩

end LocalComparison

section BasalProduct

/-- The closure of a straight basal product is the product of the
closure. Approximation is performed at the point's own height. -/
theorem closure_basal_product {n : ℕ} (U : Set (Ambient n)) :
    closure (dropLast ⁻¹' U) = dropLast ⁻¹' closure U := by
  refine subset_antisymm ((continuous_dropLast n).closure_preimage_subset U) ?_
  intro x hx
  change dropLast x ∈ closure U at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := hx ε hε
  refine ⟨atHeight y x, show dropLast (atHeight y x) ∈ U by rwa [atHeight_drop], ?_⟩
  rw [dist_comm, atHeight_dist, dist_comm]
  exact hdist

private theorem frontier_basal_product {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U) :
    frontier (dropLast ⁻¹' U) = dropLast ⁻¹' frontier U := by
  rw [frontier, frontier, closure_basal_product,
    (hU.preimage (continuous_dropLast n)).interior_eq, hU.interior_eq, preimage_sdiff]

private theorem atHeight_last {n : ℕ} (x : Ambient n) (y : Ambient (n+1)) :
    atHeight x y (Fin.last n) = y (Fin.last n) := by simp [atHeight]

private theorem atHeight_ext {n : ℕ} {x y : Ambient (n+1)}
    (h : dropLast x = dropLast y) (hlast : x (Fin.last n) = y (Fin.last n)) : x = y := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases hlast (fun j => ?_) i
  exact congrArg (fun u : Ambient n => u j) h

private theorem atHeight_self {n : ℕ} (x : Ambient (n+1)) : atHeight (dropLast x) x = x :=
  atHeight_ext (atHeight_drop _ _) (atHeight_last _ _)

private theorem atHeight_dist_same_height {n : ℕ} (x y : Ambient n) (p : Ambient (n+1)) :
    dist (atHeight x p) (atHeight y p) = dist x y := by
  have he : atHeight x (atHeight y p) = atHeight x p :=
    atHeight_ext (by simp [atHeight_drop]) (by simp [atHeight_last])
  rw [← he, atHeight_dist, atHeight_drop]

private theorem dist_of_same_projection {n : ℕ} {x y : Ambient (n+1)}
    (h : dropLast x = dropLast y) :
    dist x y = |x (Fin.last n) - y (Fin.last n)| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  have he (i : Fin n) : x i.castSucc = y i.castSucc :=
    congrArg (fun p : Ambient n => p i) h
  simp [he, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem ball_basal_product_of_horizontal {n : ℕ} {U : Set (Ambient n)}
    {p : Ambient (n+1)} {s : ℝ} (h : ball (dropLast p) s ⊆ U) :
    ball p s ⊆ dropLast ⁻¹' U :=
  fun x hx => h ((dropLast_dist_le x p).trans_lt hx)

/-- The straight basal product inherits two-sided corkscrews with a
factor-two loss of aperture when the testing balls are Euclidean. -/
theorem twoSidedPhaseBalls_basal_product {n : ℕ} {U : Set (Ambient n)}
    (hU : IsOpen U) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (h : TwoSidedPhaseBalls U a) :
    TwoSidedPhaseBalls (dropLast ⁻¹' U) (a/2) := by
  intro z hz r hr
  have hzb : dropLast z ∈ frontier U := by
    rw [frontier_basal_product hU] at hz
    exact hz
  obtain ⟨x, y, hx, hy⟩ := h (dropLast z) hzb (r/2) (half_pos hr)
  have hradius : (a/2)*r = a*(r/2) := by ring
  have hp {p : Ambient n} {F : Set (Ambient n)}
      (hp : ball p (a*(r/2)) ⊆ F ∩ ball (dropLast z) (r/2)) :
      ball (atHeight p z) ((a/2)*r) ⊆ (dropLast ⁻¹' F) ∩ ball z r := by
    rw [hradius]
    refine subset_inter (ball_basal_product_of_horizontal ?_) ?_
    · rw [atHeight_drop]
      exact hp.trans inter_subset_left
    · apply ball_subset_ball'
      rw [atHeight_dist]
      have hnear : dist p (dropLast z) < r/2 :=
        (hp (mem_ball_self (mul_pos ha (half_pos hr)))).2
      have hsmall := mul_le_mul_of_nonneg_right ha₁ (half_pos hr).le
      linarith
  refine ⟨atHeight x z, atHeight y z, hp hx, ?_⟩
  simpa only [closure_basal_product, preimage_compl] using (hp hy)

private theorem atHeight_down_height {n : ℕ} (u : Ambient n) (x : Ambient (n+1)) (t : ℝ) :
    atHeight u (down x (x (Fin.last n)-t)) (Fin.last n) = t := by
  rw [atHeight_last, down_last, sub_sub_cancel]

/-- A chain in the basal slice lifts at the initial height. A vertical
chain at its final projection completes the straight product chain. -/
theorem clearedBallChain_basal_product {n : ℕ} {U : Set (Ambient n)}
    {x y : Ambient (n+1)} {s : ℝ} {N M : ℕ} (_hs : 0 < s) (hM : 0 < M)
    (hheight : |x (Fin.last n)-y (Fin.last n)| ≤ (M:ℝ)*s)
    (hh : ClearedBallChain U (dropLast x) (dropLast y) s N) :
    ClearedBallChain (dropLast ⁻¹' U) x y s (N+M) := by
  obtain ⟨f, hf₀, hfN, hstep, hball⟩ := hh
  let mid := atHeight (dropLast y) x
  have hhorizontal : ClearedBallChain (dropLast ⁻¹' U) x mid s N := by
    refine ⟨fun i => atHeight (f i) x, ?_, ?_, ?_, ?_⟩
    · change atHeight (f 0) x = x
      rw [hf₀, atHeight_self]
    · change atHeight (f N) x = mid
      rw [hfN]
    · intro i hi
      rw [atHeight_dist_same_height]
      exact hstep i hi
    · intro i hi
      apply ball_basal_product_of_horizontal
      rw [atHeight_drop]
      exact hball i hi
  have hyball : ball (dropLast y) (4*s) ⊆ U := hfN ▸ hball N le_rfl
  have hvertical : ClearedBallChain (dropLast ⁻¹' U) mid y s M := by
    let t (i : ℕ) := x (Fin.last n) + (i:ℝ)/(M:ℝ)*(y (Fin.last n)-x (Fin.last n))
    let g (i : ℕ) := atHeight (dropLast y) (down x (x (Fin.last n)-t i))
    have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have hdrop (i : ℕ) : dropLast (g i) = dropLast y := atHeight_drop _ _
    have hgheight (i : ℕ) : g i (Fin.last n) = t i := atHeight_down_height _ _ _
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · exact atHeight_ext ((hdrop _).trans (atHeight_drop _ _).symm)
        (by rw [hgheight, atHeight_last]; simp [t])
    · exact atHeight_ext (hdrop _) (by rw [hgheight]; simp [t, hM₀.ne'])
    · intro i _
      rw [dist_of_same_projection ((hdrop i).trans (hdrop (i+1)).symm), hgheight, hgheight]
      have hdiff : t i-t (i+1) = (x (Fin.last n)-y (Fin.last n))/(M:ℝ) := by
        dsimp [t]
        push_cast
        ring
      rw [hdiff, abs_div, abs_of_pos hM₀]
      exact (div_le_iff₀ hM₀).mpr (by simpa only [mul_comm s] using hheight)
    · intro i _
      apply ball_basal_product_of_horizontal
      rwa [hdrop]
  exact hhorizontal.trans hvertical

/-- The fixed-amplitude physical cap slice is exactly the straight basal
product in the swept coordinates, including amplitude zero. -/
theorem fixedAmplitude_sweptCap_chain {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (a : ℝ)
    {x y : Ambient (n+1)} {s : ℝ} {N M : ℕ} (hs : 0 < s) (hM : 0 < M)
    (hheight : |x (Fin.last n)-y (Fin.last n)| ≤ (M:ℝ)*s)
    (hc : ClearedBallChain (physicalCapSlice H c K (fun _ => a) 0)
      (dropLast x) (dropLast y) s N) :
    ClearedBallChain (sweptCap H c K (fun _ => a)) x y s (N+M) :=
  clearedBallChain_basal_product hs hM hheight hc

theorem fixedAmplitude_sweptCap_phaseBalls {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (a : ℝ)
    (hU : IsOpen (physicalCapSlice H c K (fun _ => a) 0))
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (h : TwoSidedPhaseBalls (physicalCapSlice H c K (fun _ => a) 0) b) :
    TwoSidedPhaseBalls (sweptCap H c K (fun _ => a)) (b/2) :=
  twoSidedPhaseBalls_basal_product hU hb hb₁ h

theorem fixedAmplitude_sweptCap_exterior_chain {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (a : ℝ)
    {x y : Ambient (n+1)} {s : ℝ} {N M : ℕ} (hs : 0 < s) (hM : 0 < M)
    (hheight : |x (Fin.last n)-y (Fin.last n)| ≤ (M:ℝ)*s)
    (hc : ClearedBallChain (closure (physicalCapSlice H c K (fun _ => a) 0))ᶜ
      (dropLast x) (dropLast y) s N) :
    ClearedBallChain (closure (sweptCap H c K (fun _ => a)))ᶜ x y s (N+M) := by
  have he : sweptCap H c K (fun _ => a) = dropLast ⁻¹' physicalCapSlice H c K (fun _ => a) 0 := rfl
  rw [he, closure_basal_product, ← preimage_compl]
  exact clearedBallChain_basal_product hs hM hheight hc

/-- The geometric chain feeds the existing interior harmonic-measure
estimate. Almost-sure finite exit remains an explicit analytic input. -/
theorem ClearedBallChain.harmonicMeasure_le {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {x y : Ambient n} {s : ℝ} (hs : 0 < s) {N : ℕ}
    (h : ClearedBallChain U x y s N) :
    harmonicMeasure U x S ≤ ((2 : ℝ≥0∞)^n)^N * harmonicMeasure U y S := by
  obtain ⟨p, hp₀, hpN, hstep, hball⟩ := h
  have hh := harmonicMeasure_le_harnack_chain hn hU hS hFin p (fun _ => s) N
    (fun _ _ => hs) hstep (fun j hj =>
      (ball_subset_ball (by linarith : 2*s ≤ 4*s)).trans (hball (j+1) (Nat.succ_le_of_lt hj)))
  simpa only [hp₀, hpN] using hh

theorem VariableClearedBallChain.harmonicMeasure_le {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {x y : Ambient n} {N : ℕ} (h : VariableClearedBallChain U x y N) :
    harmonicMeasure U x S ≤ ((2 : ℝ≥0∞)^n)^N * harmonicMeasure U y S := by
  obtain ⟨p, r, hp₀, hpN, hstep⟩ := h
  have hh := harmonicMeasure_le_harnack_chain hn hU hS hFin p r N
    (fun i hi => (hstep i hi).1) (fun i hi => (hstep i hi).2.1) (fun i hi =>
      (ball_subset_ball (by linarith [(hstep i hi).1] : 2*r i ≤ 4*r i)).trans
        (hstep i hi).2.2.2)
  simpa only [hp₀, hpN] using hh

end BasalProduct

end ABG5
