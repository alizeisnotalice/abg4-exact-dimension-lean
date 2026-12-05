module

public import ABG5.PhaseFluxDoubling

@[expose] public section

namespace ABG5

open Harmonic Metric Set

/-- A fixed-radius chain stays within the radius accounted for by its
step count and the clearance balls at those steps. -/
theorem ClearedBallChain.localize {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {p q x : E} {s R : ℝ} {N : ℕ} (hs : 0 ≤ s)
    (hfit : dist p x + ((N:ℝ)+4)*s ≤ R) (h : ClearedBallChain D p q s N) :
    ClearedBallChain (D ∩ ball x R) p q s N := by
  obtain ⟨f, hf₀, hfN, hstep, hball⟩ := h
  have htravel (i : ℕ) (hi : i ≤ N) : dist (f i) x ≤ dist p x+(i:ℝ)*s := by
    induction i with
    | zero => simp [hf₀]
    | succ i ih =>
      have hil : i < N := Nat.lt_of_succ_le hi
      have h := ih hil.le
      have hs' := hstep i hil
      push_cast
      linarith [dist_triangle (f (i+1)) (f i) x, dist_comm (f (i+1)) (f i)]
  refine ⟨f, hf₀, hfN, hstep, ?_⟩
  intro i hi
  refine subset_inter (hball i hi) (ball_subset_ball' ?_)
  have hii := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ N) hs
  linarith [htravel i hi]

private theorem ball_at_clearance {n : ℕ} {D : Set (Ambient n)} {p : Ambient n} :
    ball p (infDist p Dᶜ) ⊆ D := by
  intro q hq
  by_contra hqD
  have h := infDist_le_dist_of_mem (x := p) (show q ∈ Dᶜ from hqD)
  rw [dist_comm] at h
  exact hq.not_ge h

private theorem nearest_boundary_anchor {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (hne : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D) :
    ∃ y ∈ frontier D, dist p y = infDist p Dᶜ := by
  obtain ⟨y, hy, hdist⟩ := hD.isClosed_compl.exists_infDist_eq_dist hne p
  have hd : 0 < infDist p Dᶜ :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hp)
  have hy' : y ∈ closure D := by
    apply closure_mono (ball_at_clearance (D := D) (p := p))
    rw [closure_ball p hd.ne', mem_closedBall, dist_comm, hdist]
  exact ⟨y, ⟨hy', by simpa only [hD.interior_eq, mem_compl_iff] using hy⟩, hdist.symm⟩

private theorem fixed_step_in_window {n : ℕ} {D : Set (Ambient n)}
    {A a aperture : ℝ} (ha : 0 < a) (hap : 0 < aperture)
    {N : ℕ} (htest : BoundedPhaseChainTest D (frontier D) A aperture N)
    {o z p q : Ambient n} {r ρ R : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hR : (4+((N:ℝ)+4)*aperture*a)*r ≤ R)
    (hz : z ∈ frontier D) (hpo : dist p o ≤ 3*r)
    (hpz : dist p z ≤ A*(a*ρ)) (hpq : dist p q ≤ A*(a*ρ))
    (hp : ball p (a*ρ) ⊆ D) (hq : ball q (a*ρ) ⊆ D) :
    VariableClearedBallChain (D ∩ ball o R) p q N := by
  have hs : 0 < aperture*(a*ρ) := mul_pos hap (mul_pos ha hρ)
  have hfit : dist p o + ((N:ℝ)+4)*(aperture*(a*ρ)) ≤ R := by
    calc
      _ ≤ 3*r + (((N:ℝ)+4)*aperture*a)*r := by
        apply add_le_add hpo
        rw [show ((N:ℝ)+4)*(aperture*(a*ρ)) = (((N:ℝ)+4)*aperture*a)*ρ by ring]
        exact mul_le_mul_of_nonneg_left hρr (by positivity)
      _ ≤ (4+((N:ℝ)+4)*aperture*a)*r := by linarith
      _ ≤ _ := hR
  exact (ClearedBallChain.localize hs.le hfit
    (htest z hz (a*ρ) (mul_pos ha hρ) p q hpz hpq hp hq)).variable hs

/-- Ascend from an existing corkscrew or a point at its nearest boundary
anchor. Every step is made in the same window, independently of the
number of dyadic scales. -/
private theorem localized_dyadic_ladder {n : ℕ} {D : Set (Ambient n)}
    {A a aperture : ℝ} (ha : 0 < a) (hA : 8 ≤ A*a) (hap : 0 < aperture)
    {N : ℕ} (htest : BoundedPhaseChainTest D (frontier D) A aperture N)
    (hcork : ∀ x ∈ frontier D, ∀ r > 0, ∃ y, dist y x ≤ r ∧ ball y (a*r) ⊆ D)
    {o z p : Ambient n} {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hR : (4+((N:ℝ)+4)*aperture*a)*r ≤ R)
    (hz : z ∈ frontier D) (hzo : dist z o ≤ 2*r)
    (hpz : dist p z ≤ ρ) (hp : ball p (a*ρ) ⊆ D)
    (j : ℕ) (hj : (2:ℝ)^j*ρ ≤ r) :
    ∃ q, dist q z ≤ (2:ℝ)^j*ρ ∧ ball q (a*((2:ℝ)^j*ρ)) ⊆ D ∧
      VariableClearedBallChain (D ∩ ball o R) p q (N*j) ∧
      VariableClearedBallChain (D ∩ ball o R) q p (N*j) := by
  let scale (i : ℕ) := (2:ℝ)^i*ρ
  have hscale (i : ℕ) : 0 < scale i := mul_pos (pow_pos (by norm_num) _) hρ
  have hsUpper (i : ℕ) (hi : i ≤ j) : scale i ≤ r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hρ.le).trans hj
  have hscaleSucc (i : ℕ) : scale (i+1) = 2*scale i := by
    dsimp [scale]
    rw [pow_succ']
    ring
  choose f hf hfball using fun i => hcork z hz (scale i) (hscale i)
  let g (i : ℕ) := if i = 0 then p else f i
  have hg (i : ℕ) : dist (g i) z ≤ scale i := by
    by_cases hi : i = 0
    · subst i
      simpa [g, scale] using hpz
    · simpa [g, hi] using hf i
  have hgball (i : ℕ) : ball (g i) (a*scale i) ⊆ D := by
    by_cases hi : i = 0
    · subst i
      simpa [g, scale] using hp
    · simpa [g, hi] using hfball i
  have hloc (i : ℕ) (hi : i ≤ j) : dist (g i) o ≤ 3*r := by
    linarith [dist_triangle (g i) z o, hg i, hsUpper i hi]
  have hstep (i : ℕ) (hi : i < j) :
      VariableClearedBallChain (D ∩ ball o R) (g i) (g (i+1)) N ∧
      VariableClearedBallChain (D ∩ ball o R) (g (i+1)) (g i) N := by
    have hh := mul_le_mul_of_nonneg_right hA (hscale i).le
    have hBudget : 8*scale i ≤ A*(a*scale i) := by simpa [mul_assoc] using hh
    have hNext := hg (i+1)
    rw [hscaleSucc] at hNext
    have hpair : dist (g i) (g (i+1)) ≤ A*(a*scale i) := by
      linarith [(hscale i).le, hg i, dist_triangle (g i) z (g (i+1)), dist_comm z (g (i+1))]
    have hbnext : ball (g (i+1)) (a*scale i) ⊆ D := by
      refine (ball_subset_ball ?_).trans (hgball (i+1))
      rw [hscaleSucc]
      exact mul_le_mul_of_nonneg_left (by linarith [(hscale i).le]) ha.le
    exact ⟨fixed_step_in_window ha hap htest hr (hscale i) (hsUpper i hi.le) hR hz
        (hloc i hi.le) (by linarith [hg i, (hscale i).le]) hpair (hgball i) hbnext,
      fixed_step_in_window ha hap htest hr (hscale i) (hsUpper i hi.le) hR hz
        (hloc (i+1) (Nat.succ_le_of_lt hi)) (by linarith [(hscale i).le]) (by rwa [dist_comm]) hbnext (hgball i)⟩
  have hAll (i : ℕ) (hi : i ≤ j) :
      VariableClearedBallChain (D ∩ ball o R) p (g i) (N*i) ∧
      VariableClearedBallChain (D ∩ ball o R) (g i) p (N*i) := by
    induction i with
    | zero =>
      have htriv : VariableClearedBallChain (D ∩ ball o R) p p 0 :=
        ⟨fun _ => p, fun _ => 1, rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
      simpa [g] using And.intro htriv htriv
    | succ i ih =>
      have hi' : i < j := Nat.lt_of_succ_le hi
      rw [Nat.mul_succ]
      exact ⟨(ih hi'.le).1.trans (hstep i hi').1,
        (show N+N*i = N*i+N by omega) ▸ (hstep i hi').2.trans (ih hi'.le).2⟩
  exact ⟨g j, hg j, hgball j, (hAll j le_rfl).1, (hAll j le_rfl).2⟩

/-- Both directed analytic chains live in the same fixed enlargement
of the entrance ball. The logarithm counts only the ascent from the
entrance's own clearance. The reference corkscrew takes three dyadic
steps from scale `r/8` to scale `r`. -/
theorem localized_log_harnackChains_of_bounded_phase_test {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {A a aperture : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hA : 8 ≤ A*a) (hap : 0 < aperture)
    {N : ℕ} (htest : BoundedPhaseChainTest D (frontier D) A aperture N)
    (hballs : TwoSidedPhaseBalls D a)
    {x z w : Ambient n} {r R s : ℝ} (hr : 0 < r)
    (hR : (4+((N:ℝ)+4)*aperture*a)*r ≤ R)
    (hx : x ∈ frontier D) (hz : z ∈ D ∩ sphere x r)
    (hw : w ∈ ball x (r/8)) (hwball : ball w (a*r/8) ⊆ D)
    (hs : 0 < s) (hclear : s*r ≤ infDist z Dᶜ) :
    z ∈ D ∩ ball x R ∧ w ∈ D ∩ ball x R ∧
      (∃ m : ℕ, Nonempty (InteriorHarnackChain (D ∩ ball x R) z w m) ∧
        (m:ℝ) ≤ 4*(N:ℝ) + ((N:ℝ)/Real.log 2)*Real.log s⁻¹) ∧
      (∃ m : ℕ, Nonempty (InteriorHarnackChain (D ∩ ball x R) w z m) ∧
        (m:ℝ) ≤ 4*(N:ℝ) + ((N:ℝ)/Real.log 2)*Real.log s⁻¹) := by
  have hxout : x ∈ Dᶜ := fun h => hx.2 (by rwa [hD.interior_eq])
  have hne : Dᶜ.Nonempty := ⟨x, hxout⟩
  let d := infDist z Dᶜ
  have hd : 0 < d := (mul_pos hs hr).trans_le hclear
  have hzx : dist z x = r := hz.2
  have hdr : d ≤ r := (infDist_le_dist_of_mem hxout).trans_eq hzx
  have hRr : r < R := by
    have hR' : 4*r ≤ R := (le_add_of_nonneg_right (by positivity :
      0 ≤ ((N:ℝ)+4)*aperture*a*r)).trans (by linarith : 4*r+((N:ℝ)+4)*aperture*a*r ≤ R)
    linarith
  have hwx : dist w x < r/8 := hw
  have hwD : w ∈ D := hwball (mem_ball_self (by positivity))
  refine ⟨⟨hz.1, by rwa [mem_ball, hzx]⟩, ⟨hwD, mem_ball.mpr (hwx.trans (by linarith))⟩, ?_⟩
  obtain ⟨u, hu, hzu⟩ := nearest_boundary_anchor hD hne hz.1
  have hux : dist u x ≤ 2*r := by linarith [dist_triangle u z x, dist_comm u z]
  have hRatio : 1 ≤ r/d := (le_div_iff₀ hd).mpr (by simpa using hdr)
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hRatio (by norm_num : (1:ℝ) < 2)
  have hscaled : (2:ℝ)^j*d ≤ r := (le_div_iff₀ hd).mp hjlo
  have hscaled' : r/2 < (2:ℝ)^j*d := by
    have hh := (div_lt_iff₀ hd).mp hjhi
    rw [pow_succ'] at hh
    linarith
  have hcork (b : Ambient n) (hb : b ∈ frontier D) (t : ℝ) (ht : 0 < t) :
      ∃ c, dist c b ≤ t ∧ ball c (a*t) ⊆ D := by
    obtain ⟨c, _, hc, _⟩ := hballs b hb t ht
    exact ⟨c, ((hc (mem_ball_self (mul_pos ha ht))).2 : dist c b < t).le,
      hc.trans inter_subset_left⟩
  have hzball : ball z (a*d) ⊆ D :=
    (ball_subset_ball (mul_le_of_le_one_left hd.le ha₁)).trans ball_at_clearance
  obtain ⟨p, hpu, hpball, hzp, hpz⟩ := localized_dyadic_ladder ha hA hap htest hcork
    hd hr hR hu hux hzu.le hzball j hscaled
  obtain ⟨q, hqx, hqball, hwq, hqw⟩ := localized_dyadic_ladder ha hA hap htest hcork (o := x)
    (div_pos hr (by norm_num : (0:ℝ) < 8)) hr hR hx (by rw [dist_self]; positivity)
    hwx.le (by simpa only [mul_div_assoc] using hwball) 3 (by norm_num; linarith)
  have hqx' : dist q x ≤ r := by norm_num at hqx; linarith
  have hpux : dist p u ≤ r := hpu.trans hscaled
  have hpx : dist p x ≤ 3*r := by linarith [dist_triangle p u x]
  have hqu : dist q u ≤ 3*r := by linarith [dist_triangle q x u, dist_comm x u]
  have hpq : dist p q ≤ 4*r := by linarith [dist_triangle p u q, dist_comm u q]
  have hAbridge : 4*r ≤ A*(a*(r/2)) := by
    have hh := mul_le_mul_of_nonneg_right hA (half_pos hr).le
    linarith
  have hpB : ball p (a*(r/2)) ⊆ D :=
    (ball_subset_ball (mul_le_mul_of_nonneg_left hscaled'.le ha.le)).trans hpball
  have hqB : ball q (a*(r/2)) ⊆ D := by
    refine (ball_subset_ball ?_).trans hqball
    norm_num
    linarith [mul_nonneg ha.le hr.le]
  have hpqChain : VariableClearedBallChain (D ∩ ball x R) p q N :=
    fixed_step_in_window ha hap htest hr (half_pos hr) (half_lt_self hr).le hR hu hpx
      (by linarith) (hpq.trans hAbridge) hpB hqB
  have hqpChain : VariableClearedBallChain (D ∩ ball x R) q p N :=
    fixed_step_in_window ha hap htest hr (half_pos hr) (half_lt_self hr).le hR hu (by linarith)
      (hqu.trans (by linarith)) (by rw [dist_comm]; exact hpq.trans hAbridge) hqB hpB
  have hln : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hJ : (j:ℝ) ≤ Real.log s⁻¹/Real.log 2 := by
    have hh : r/d ≤ s⁻¹ := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hd hs).mpr (by linarith [hclear])
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) _) (hjlo.trans hh)
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hln).mpr hlog
  let m := N*j+N+N*3
  have hLen : (m:ℝ) ≤ 4*(N:ℝ) + ((N:ℝ)/Real.log 2)*Real.log s⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg N)
    dsimp [m]
    push_cast
    have he : (N:ℝ)*(Real.log s⁻¹/Real.log 2) = ((N:ℝ)/Real.log 2)*Real.log s⁻¹ := by ring
    rw [he] at hh
    linarith
  have hTo : VariableClearedBallChain (D ∩ ball x R) z w m := (hzp.trans hpqChain).trans hqw
  have hFrom : VariableClearedBallChain (D ∩ ball x R) w z m := by
    have h := (hwq.trans hqpChain).trans hpz
    convert h using 1
    dsimp [m]
    ring
  exact ⟨⟨m, hTo.interiorHarnackChain, hLen⟩, ⟨m, hFrom.interiorHarnackChain, hLen⟩⟩

/-- The pointwise geometry for a physical entrance sphere and a common
larger exit window. The corkscrew can be any point with the stated
aperture at the inner reference scale. -/
def LocalizedLogPhaseChains {n : ℕ} (D : Set (Ambient n))
    (a L m₀ m₁ : ℝ) : Prop :=
  ∀ x ∈ frontier D, ∀ r > 0, ∀ R ≥ L*r, ∀ w ∈ ball x (r/8),
    ball w (a*r/8) ⊆ D → ∀ s > 0, ∀ z ∈ D ∩ sphere x r, s*r ≤ infDist z Dᶜ →
      z ∈ D ∩ ball x R ∧ w ∈ D ∩ ball x R ∧
      (∃ m : ℕ, Nonempty (InteriorHarnackChain (D ∩ ball x R) z w m) ∧
        (m:ℝ) ≤ m₀+m₁*Real.log s⁻¹) ∧
      (∃ m : ℕ, Nonempty (InteriorHarnackChain (D ∩ ball x R) w z m) ∧
        (m:ℝ) ≤ m₀+m₁*Real.log s⁻¹)

/-- A uniform bilateral phase comparison gives a common logarithmic
Harnack window for every boundary center and scale. The outer radius
can be increased for use with exterior return estimates. -/
theorem exists_localized_log_harnackChains_of_bilateral_phase_models {n : ℕ}
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L m₀ m₁ : ℝ, 1 < L ∧ 0 ≤ m₀ ∧ 0 ≤ m₁ ∧
      ∀ {D : Set (Ambient n)}, IsOpen D →
        (∀ x ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient n),
          UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball x (M*r)) (ε*r)) →
        TwoSidedPhaseBalls D (1/(4*K)) ∧ LocalizedLogPhaseChains D (1/(4*K)) L m₀ m₁ := by
  let A := 32*K
  let a := 1/(4*K)
  let aperture := 1/(32*K^2)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have hap : 0 < aperture := by dsimp [aperture]; positivity
  have hAa : 8 ≤ A*a := by
    have he : A*a = 8 := by dsimp [A,a]; field_simp; norm_num
    rw [he]
  have hM₀ : 1 ≤ M := by
    have h := mul_le_mul (by linarith : (1:ℝ) ≤ K+3) hA zero_le_one (by positivity)
    simpa only [one_mul] using h.trans hM
  have hεa : ε ≤ a := hεK.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  obtain ⟨N, hN⟩ := exists_nat_ge (32*K^3*A)
  let L := 4+((N:ℝ)+4)*aperture*a
  have hL : 1 < L := by dsimp [L]; linarith [show 0 ≤ ((N:ℝ)+4)*aperture*a by positivity]
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  refine ⟨L, 4*N, N/Real.log 2, hL, by positivity, by positivity, ?_⟩
  intro D hD hcmp
  have hballs := twoSidedPhaseBalls_of_local_comparison hD hK hM₀ hε hεa hcmp
  have htest : BoundedPhaseChainTest D (frontier D) A aperture N := by
    intro x hx r hr p q hpx hpq hp hq
    obtain ⟨V, hv, hc⟩ := hcmp x hx r hr
    rw [show aperture*r = r/(32*K^2) by dsimp [aperture]; ring]
    exact clearedBallChain_of_local_comparison hA hK hM hε hεK hr hp hq hpx hpq
      hc.solid hc.solid_rev hv.fluid hN
  refine ⟨hballs, ?_⟩
  intro x hx r hr R hR w hw hwb s hs z hz hclear
  exact localized_log_harnackChains_of_bounded_phase_test hD ha ha₁ hAa hap htest
    hballs hr hR hx hz hw hwb hs hclear

end ABG5
