module

public import ABG4.PhysicalEdgeFlux
public import Harmonic.FluxDoubling
public import Harmonic.ExitSimilarity

@[expose] public section
namespace ABG4.PhysicalLongLag
open Set Metric MeasureTheory Filter Harmonic PhysicalStage PhysicalAge OctadicWhitney
  RoundedGenerator SixFaces
open scoped ENNReal Laplacian Topology

/-- Normalized radius of the small observation balls in the long-age proof. -/
noncomputable def longScale (j : ℕ) (t : ℝ) := octadicScale (j-3)*t

private theorem longScale_pos (j : ℕ) {t : ℝ} (ht : 0 < t) : 0 < longScale j t :=
  mul_pos (octadicScale_pos _) ht

private theorem edgeRadius_lt_longScale {j : ℕ} (hj : 3 ≤ j)
    {t : ℝ} (ht : 0 < t) : 25*octadicScale j*t < longScale j t := by
  have he : j = (j-3)+3 := by omega
  calc
    _ = (25*octadicScale 3)*(octadicScale (j-3)*t) := by
      conv_lhs => rw [he, octadicScale_add]
      ring
    _ < longScale j t := by
      exact mul_lt_of_lt_one_left (longScale_pos j ht) (by norm_num [octadicScale])

/-- Place only balls whose (2s_j)-neighborhood of a curve sample meets
the terminal boundary, then move the center to such a boundary point. -/
theorem long_curve_cover {F : Set (Ambient 3)} {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : 3 ≤ j) (f : ℝ → Ambient 3)
    (hLip : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, dist (f u) (f v) ≤ 2*t*|u-v|) :
    ∃ z : Finset (Ambient 3), (∀ x ∈ z, x ∈ F) ∧
      (z.card : ℝ) ≤ 4*t/longScale j t ∧
      (F ∩ {x | ∃ u ∈ Icc (0:ℝ) 1, dist x (f u) < 25*octadicScale j*t}) ⊆
        ⋃ x ∈ z, ball x (4*longScale j t) := by
  classical
  let s := longScale j t
  let W : ℕ := 8^(j-3)
  let N := 2*W
  have hW : 0 < W := by positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hScale : s = t/(W:ℝ) := by
    simp [s, longScale, W, octadicScale, div_eq_mul_inv, mul_comm]
  have hStep : (2*t)/(N:ℝ) = s := by
    rw [hScale]
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  let anchor (i : ℕ) := f ((i:ℝ)/(N:ℝ))
  let idx := (Finset.range (N+1)).filter fun i => (F ∩ ball (anchor i) (2*s)).Nonempty
  let pick (i : ℕ) : Ambient 3 :=
    if h : (F ∩ ball (anchor i) (2*s)).Nonempty then h.choose else 0
  let points := idx.image pick
  have pick_mem {i : ℕ} (hi : i ∈ idx) : pick i ∈ F ∩ ball (anchor i) (2*s) := by
    have hn := (Finset.mem_filter.mp hi).2
    rw [show pick i = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨points, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (pick_mem hi).1
  · have hc : points.card ≤ N+1 := Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    have hsize : (N:ℝ)+1 ≤ 4*t/s := by
      have hn : (1:ℝ) ≤ W := by exact_mod_cast hW
      rw [hScale]
      have hz : 4*t/(t/(W:ℝ)) = 4*(W:ℝ) := by field_simp
      rw [hz]
      simp only [N, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact (show (points.card:ℝ) ≤ (N:ℝ)+1 by exact_mod_cast hc).trans hsize
  · rintro x ⟨hx, u, hu, hux⟩
    let i := ⌊(N:ℝ)*u⌋₊
    have hNu : 0 ≤ (N:ℝ)*u := mul_nonneg hN'.le hu.1
    have hlow : (i:ℝ) ≤ (N:ℝ)*u := Nat.floor_le hNu
    have hup : (N:ℝ)*u < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have hiN : i ≤ N := by
      exact_mod_cast hlow.trans (mul_le_of_le_one_right hN'.le hu.2)
    have hv : (i:ℝ)/(N:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN'.le, (div_le_one hN').mpr (by exact_mod_cast hiN)⟩
    have hd : dist (f u) (anchor i) < s := by
      have h := hLip u hu ((i:ℝ)/(N:ℝ)) hv
      have hb : (i:ℝ)/(N:ℝ) ≤ u := (div_le_iff₀ hN').2 (by linarith only [hlow])
      have hc : u-(i:ℝ)/(N:ℝ) < 1/(N:ℝ) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN']
        linarith only [hup]
      rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h
      exact h.trans_lt (by simpa only [← div_eq_mul_inv, mul_one_div, hStep] using
        (mul_lt_mul_of_pos_left hc (by positivity : 0 < 2*t)))
    have hxs : dist x (anchor i) < 2*s := by
      have htri := dist_triangle x (f u) (anchor i)
      linarith only [htri, hux.trans (edgeRadius_lt_longScale hj ht), hd]
    have hi : i ∈ idx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiN), ⟨x, hx, mem_ball.mpr hxs⟩⟩
    have hh := mem_ball.mp (pick_mem hi).2
    apply mem_iUnion₂.mpr
    refine ⟨pick i, Finset.mem_image_of_mem pick hi, mem_ball.mpr ?_⟩
    have hab := dist_triangle x (anchor i) (pick i)
    rw [dist_comm (anchor i)] at hab
    linarith only [hab, hxs, hh]


private theorem planar_profile_stopped_mean {D V : Set (Ambient 3)} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVD : V ⊆ D) {p : Ambient 3} (hp : p ∈ V) :
    planarFluxPotential D p = ∫ y, planarFluxPotential D y ∂harmonicMeasure V p := by
  apply integral_harmonicMeasure_eq_of_laplacian_zero_on (by decide) hD hDc hV hVb hVD hp hCont
    (planarFluxPotential_nonneg hD hUp hBelow)
    ((contDiffOn_planarFluxPotential hD hUp hBelow).of_le (by simp))
  intro y hy
  exact (harmonicOnNhd_planarFluxPotential hD hUp hBelow y hy).2.eq_of_nhds

/-- In a single shell, only the local first exits still in the domain
contribute to the stopped mean of the actual outward profile. -/
theorem planar_profile_one_shell {D : Set (Ambient 3)} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) {z p : Ambient 3} {R B : ℝ}
    (hB : 0 ≤ B) (hp : p ∈ D ∩ ball z R)
    (profile : ∀ x ∈ closedBall z R, planarFluxPotential D x ≤ B)
    (survival : harmonicMeasure (D ∩ ball z R) p D ≤ ENNReal.ofReal (Certificate.theta : ℝ)) :
    planarFluxPotential D p ≤ (Certificate.theta : ℝ)*B := by
  let V := D ∩ ball z R
  let μ := harmonicMeasure V p
  have hV : IsOpen V := hD.inter isOpen_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) p hV hVb
  have hSupport : ∀ᵐ x ∂μ, x ∈ closedBall z R := by
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hV hp)] with x hx
    exact (isClosed_closedBall.closure_subset_iff.mpr (inter_subset_right.trans ball_subset_closedBall))
      (frontier_subset_closure hx)
  have hProfileInt : Integrable (planarFluxPotential D) μ := by
    refine (integrable_const B).mono' hCont.aestronglyMeasurable ?_
    filter_upwards [hSupport] with x hx
    rw [Real.norm_of_nonneg (planarFluxPotential_nonneg hD hUp hBelow x)]
    exact profile x hx
  have hInd : Integrable (D.indicator (fun _ : Ambient 3 => B)) μ :=
    (integrable_const B).indicator hD.measurableSet
  have hProb : μ.real D ≤ (Certificate.theta : ℝ) := by
    have hθ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top survival).trans_eq (ENNReal.toReal_ofReal hθ)
  rw [planar_profile_stopped_mean hD hDc hUp hBelow hCont hV hVb inter_subset_left hp]
  calc
    _ ≤ ∫ x, D.indicator (fun _ : Ambient 3 => B) x ∂μ := by
      apply integral_mono_ae hProfileInt hInd
      filter_upwards [hSupport] with x hx
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD]
        exact profile x hx
      · rw [indicator_of_notMem hxD, planarFluxPotential_eq_zero_of_notMem hD hxD]
    _ = μ.real D * B := by rw [integral_indicator_const _ hD.measurableSet, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hProb hB

/-- Iterate at the actual nested spherical exit domains, with the
one-shell survival estimate supplied by the translated cone. -/
theorem planar_profile_shells {D : Set (Ambient 3)} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (z : Ambient 3)
    (R : ℕ → ℝ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (outer : ∀ x ∈ closedBall z (R m), planarFluxPotential D x ≤ B)
    (hNested : ∀ k < m, closedBall z (R k) ⊆ ball z (R (k+1)))
    (shell : ∀ k < m, ∀ y ∈ D ∩ closedBall z (R k),
      harmonicMeasure (D ∩ ball z (R (k+1))) y D ≤ ENNReal.ofReal (Certificate.theta : ℝ)) :
    ∀ x ∈ closedBall z (R 0), planarFluxPotential D x ≤ (Certificate.theta : ℝ)^m*B := by
  have hθ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
  have hIter (n : ℕ) (hn : n ≤ m) :
      ∀ x ∈ closedBall z (R (m-n)), planarFluxPotential D x ≤ (Certificate.theta : ℝ)^n*B := by
    induction n with
    | zero => simpa using outer
    | succ n ih =>
      intro x hx
      by_cases hxD : x ∈ D
      · have hk : m-(n+1) < m := by omega
        have hp : x ∈ D ∩ ball z (R ((m-(n+1))+1)) :=
          ⟨hxD, hNested _ hk hx⟩
        have hEq : m-(n+1)+1 = m-n := by omega
        have hBound : ∀ y ∈ closedBall z (R ((m-(n+1))+1)),
            planarFluxPotential D y ≤ (Certificate.theta : ℝ)^n*B := by
          rw [hEq]
          exact ih (by omega)
        have hs := planar_profile_one_shell hD hDc hUp hBelow hCont
          (by positivity) hp hBound (shell _ hk x ⟨hxD, hx⟩)
        simpa only [pow_succ', mul_assoc] using hs
      · rw [planarFluxPotential_eq_zero_of_notMem hD hxD]
        positivity
  simpa only [Nat.sub_self] using hIter m le_rfl


/-- A literal translated cone for an outer ball, measured in its chosen
orthogonal frame. The apex displacement is one octadic 24-shell. -/
def ShellCone (D : Set (Ambient 3)) (z : Ambient 3) (R : ℝ) : Prop :=
  ∃ a ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
    dist z a ≤ R*octadicScale 24 ∧ D ∩ ball z R ⊆ L ⁻¹' Cone.coneSector (L a)

/-- Actual Brownian survival across one octadic 24-shell follows by
rotating the physical exit law and applying the angular barrier. -/
theorem shell_survival_of_cone {D : Set (Ambient 3)} (hD : IsOpen D)
    {z p : Ambient 3} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ D) (hInner : dist p z ≤ R*octadicScale 24) (hCone : ShellCone D z R) :
    harmonicMeasure (D ∩ ball z R) p D ≤ ENNReal.ofReal (Certificate.theta : ℝ) := by
  obtain ⟨a, ha, L, hZA, hDcone⟩ := hCone
  let V := D ∩ ball z R
  let W := L '' V
  have hV : IsOpen V := hD.inter isOpen_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hW : IsOpen W := L.toHomeomorph.isOpenMap _ hV
  have hWb : Bornology.IsBounded W := isBounded_ball.subset
    (show W ⊆ ball (L z) R by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_ball.mpr (L.isometry.dist_eq y z ▸ mem_ball.mp hy.2))
  have hsmall : R*octadicScale 24 < R/2 :=
    (mul_lt_mul_of_pos_left (by norm_num [octadicScale] : octadicScale 24 < 1/2) hR).trans_eq (by ring)
  have hpV : p ∈ V := ⟨hp, mem_ball.mpr (hInner.trans_lt (hsmall.trans (half_lt_self hR)))⟩
  have hpW : L p ∈ W := mem_image_of_mem _ hpV
  have haW : L a ∉ W := by
    rintro ⟨y, hy, he⟩
    exact ha (L.injective he ▸ hy.1)
  have hSector : W ⊆ Cone.coneSector (L a) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hDcone hy
  have hInit : dist (L p) (L a)/(R/2) ≤ 4/8^24 := by
    rw [L.isometry.dist_eq, div_le_iff₀ (half_pos hR)]
    have htri := dist_triangle p z a
    have hgeom : (4/8^24)*(R/2) = 2*(R*octadicScale 24) := by norm_num [octadicScale]; ring
    rw [hgeom]
    linarith only [htri, hInner, hZA]
  let T := {y : Ambient 3 | R/2 ≤ dist y a}
  let T' := {y : Ambient 3 | R/2 ≤ dist y (L a)}
  have hT : MeasurableSet T := (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hMeasure : harmonicMeasure V p T = harmonicMeasure W (L p) T' := by
    have he : (exitSimilarity (0 : Ambient 3) (show (0:ℝ) < 1 by norm_num) L : Ambient 3 → Ambient 3) = L := by
      funext y
      simp
    have himage : L '' T = T' := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change R/2 ≤ dist x a at hx
        change R/2 ≤ dist (L x) (L a)
        rwa [L.isometry.dist_eq]
      · intro hy
        refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
        change R/2 ≤ dist (L.symm y) a
        rw [← L.isometry.dist_eq (L.symm y) a, L.apply_symm_apply]
        exact hy
    symm
    simpa only [he, himage] using harmonicMeasure_similarity_apply_image (0 : Ambient 3)
      (by norm_num : (0:ℝ) < 1) L hV hT p
  have hOut : harmonicMeasure V p D ≤ harmonicMeasure V p T := by
    apply measure_mono_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hV hpV)] with x hx hxD
    have hn : x ∉ V := by simpa only [hV.interior_eq] using hx.2
    have hz : R ≤ dist x z := le_of_not_gt fun hz => hn ⟨hxD, mem_ball.mpr hz⟩
    have hd := dist_triangle x a z
    rw [dist_comm a z] at hd
    change R/2 ≤ dist x a
    linarith only [hd, hz, hZA.trans hsmall.le]
  have hfin : harmonicMeasure W (L p) T' ≠ ⊤ := by
    let : IsProbabilityMeasure (harmonicMeasure W (L p)) :=
      harmonicMeasure_isProbabilityMeasure (by decide) (L p) hW hWb
    exact measure_ne_top _ _
  have hCharge := Cone.exit_charge_in_punctured_cone hW hWb (L a) (L p) hpW haW hSector
    (R/2) (half_pos hR) hInit
  calc
    _ ≤ harmonicMeasure V p T := hOut
    _ = harmonicMeasure W (L p) T' := hMeasure
    _ ≤ ENNReal.ofReal (390625/134971226324992 : ℝ) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hCharge
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num [Certificate.theta])

noncomputable def shellRadius (j : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  8*longScale j t*(8 : ℝ)^(24*k)

theorem shellRadius_succ (j : ℕ) (t : ℝ) (k : ℕ) :
    shellRadius j t k = shellRadius j t (k+1)*octadicScale 24 := by
  unfold shellRadius octadicScale
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  rw [mul_assoc (8*longScale j t), mul_assoc ((8:ℝ)^(24*k)),
    mul_inv_cancel₀ (by positivity : (8:ℝ)^24 ≠ 0), mul_one]

theorem shellRadius_outer (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    shellRadius j t ((j-4)/24) ≤ 8*t := by
  have hk : 24*((j-4)/24) ≤ j-3 := by omega
  have hb : (8:ℝ)^(24*((j-4)/24)) ≤ (8:ℝ)^(j-3) :=
    pow_le_pow_right₀ (by norm_num) hk
  change 8*(((8:ℝ)^(j-3))⁻¹*t)*(8:ℝ)^(24*((j-4)/24)) ≤ _
  calc
    _ ≤ 8*(((8:ℝ)^(j-3))⁻¹*t)*(8:ℝ)^(j-3) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

/-- The required (8s_j) supremum bound for the actual physical profile. -/
theorem profile_decay_at_long_scale {D : Set (Ambient 3)} (hD : IsOpen D)
    (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (z : Ambient 3)
    (j : ℕ) {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (outer : ∀ x ∈ closedBall z (8*t), planarFluxPotential D x ≤ B)
    (cones : ∀ k < (j-4)/24, ShellCone D z (shellRadius j t (k+1))) :
    ∀ x ∈ closedBall z (8*longScale j t),
      planarFluxPotential D x ≤ (Certificate.theta : ℝ)^((j-4)/24)*B := by
  let R := shellRadius j t
  have hr (k : ℕ) : 0 < R k := by
    unfold R shellRadius
    exact mul_pos (mul_pos (by norm_num) (longScale_pos j ht)) (by positivity)
  have hOuter' : ∀ x ∈ closedBall z (R ((j-4)/24)), planarFluxPotential D x ≤ B :=
    fun x hx => outer x (closedBall_subset_closedBall (shellRadius_outer j ht.le) hx)
  have hNested (k : ℕ) (_ : k < (j-4)/24) : closedBall z (R k) ⊆ ball z (R (k+1)) := by
    apply closedBall_subset_ball
    rw [show R k = R (k+1)*octadicScale 24 from shellRadius_succ j t k]
    exact mul_lt_of_lt_one_right (hr _) (by norm_num [octadicScale])
  have hSurv (k : ℕ) (hk : k < (j-4)/24) (y : Ambient 3) (hy : y ∈ D ∩ closedBall z (R k)) :
      harmonicMeasure (D ∩ ball z (R (k+1))) y D ≤ ENNReal.ofReal (Certificate.theta : ℝ) := by
    apply shell_survival_of_cone hD (hr _) hy.1 _ (cones k hk)
    change dist y z ≤ shellRadius j t (k+1)*octadicScale 24
    rw [← shellRadius_succ j t k]
    exact mem_closedBall.mp hy.2
  have h := planar_profile_shells hD hDc hUp hBelow hCont z R _ hB hOuter' hNested hSurv
  simpa [R, shellRadius] using h


/-- The localized upper-flux test used with the distributional planar
entrance identity. The test has room on the doubled observation ball. -/
structure UpperFluxCutoff (z : Ambient 3) (r : ℝ) where
  f : Ambient 3 → ℝ
  smooth : ContDiff ℝ 3 f
  compact : HasCompactSupport f
  nonnegative : ∀ y, 0 ≤ f y
  plateau : ∀ y ∈ ball z r, 1 ≤ f y
  lapSupport : Function.support (Δ f) ⊆ closedBall z (2*r)
  lapCont : Continuous (Δ f)
  lapIntegral : (∫ y, |(Δ f) y|) ≤ (2:ℝ)^9*r

/-- The paper's (2^9r) cap estimate for the actual planar Brownian flux,
given its quantitative smooth cutoff. -/
theorem planarFlux_cap_of_cutoff {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) {z : Ambient 3} {r B : ℝ} (hB : 0 ≤ B)
    (test : UpperFluxCutoff z r)
    (profile : ∀ x ∈ closedBall z (2*r), planarFluxPotential D x ≤ B) :
    (planarEntranceMeasure hD).real (ball z r) ≤ (2:ℝ)^9*r*B := by
  let ν := planarEntranceMeasure hD
  obtain ⟨hfin, hFlux⟩ := planarEntranceMeasure_distributionalFlux hD hUp hBelow
  have : IsFiniteMeasureOnCompacts ν := hfin
  have hFi : Integrable test.f ν := test.smooth.continuous.integrable_of_hasCompactSupport test.compact
  have hInd : Integrable ((ball z r).indicator (fun _ : Ambient 3 => (1:ℝ))) ν :=
    (integrableOn_const (measure_ball_lt_top (μ := ν)).ne).integrable_indicator measurableSet_ball
  have hΔ : HasCompactSupport (Δ test.f) :=
    (isCompact_closedBall z (2*r)).of_isClosed_subset isClosed_closure
      (isClosed_closedBall.closure_subset_iff.mpr test.lapSupport)
  have hInt : Integrable (fun x => (Δ test.f) x * planarFluxPotential D x) :=
    (test.lapCont.mul hCont).integrable_of_hasCompactSupport hΔ.mul_right
  have hAbsInt : Integrable (fun x => |(Δ test.f) x|) :=
    test.lapCont.integrable_of_hasCompactSupport hΔ |>.abs
  calc
    ν.real (ball z r) = ∫ x, (ball z r).indicator (fun _ : Ambient 3 => (1:ℝ)) x ∂ν := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
    _ ≤ ∫ x, test.f x ∂ν := by
      apply integral_mono hInd hFi
      intro x
      by_cases hx : x ∈ ball z r
      · rw [indicator_of_mem hx]
        exact test.plateau x hx
      · rw [indicator_of_notMem hx]
        exact test.nonnegative x
    _ = ∫ x, (Δ test.f) x * planarFluxPotential D x := hFlux test.smooth test.compact
    _ ≤ ∫ x, |(Δ test.f) x| * B := by
      apply integral_mono hInt (hAbsInt.mul_const B)
      intro x
      by_cases hx : x ∈ closedBall z (2*r)
      · have hnonneg := planarFluxPotential_nonneg hD hUp hBelow x
        calc
          _ ≤ |(Δ test.f) x| * planarFluxPotential D x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnonneg
          _ ≤ _ := mul_le_mul_of_nonneg_left (profile x hx) (abs_nonneg _)
      · have hz : (Δ test.f) x = 0 := Function.notMem_support.mp (fun h => hx (test.lapSupport h))
        simp [hz]
    _ = (∫ x, |(Δ test.f) x|) * B := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right test.lapIntegral hB

/-- Keep the Carleson and corkscrew estimates in their original
normalization before charging the observation profile to the site aperture. -/
theorem carleson_aperture_budget {t B v mass : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    (carleson : B ≤ (2:ℝ)^(3840+14*128)*v) (lower : (t/640)*v ≤ mass) :
    t*B ≤ (2:ℝ)^5658*mass := by
  let C := (2:ℝ)^(3840+14*128)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ mass := (mul_nonneg (div_nonneg ht (by norm_num)) hv).trans lower
  have hCB : C*640 ≤ (2:ℝ)^5658 := by
    have hs : (2:ℝ)^5658 = C*(2:ℝ)^26 := by
      change (2:ℝ)^5658 = (2:ℝ)^(3840+14*128)*(2:ℝ)^26
      rw [← pow_add]
    rw [hs]
    exact mul_le_mul_of_nonneg_left (by norm_num : (640:ℝ) ≤ 2^26) hC
  calc
    _ ≤ t*(C*v) := mul_le_mul_of_nonneg_left carleson ht
    _ = (C*640)*((t/640)*v) := by
      have he (K : ℝ) : t*(K*v) = (K*640)*((t/640)*v) := by ring
      exact he C
    _ ≤ (C*640)*mass := mul_le_mul_of_nonneg_left lower (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hCB hM

/-- Indices for the grouped central horizontal, vertical and signed
diagonal lines, and for five supporting lines in each flat ring sector. -/
abbrev MarkedCurveIndex := (Fin 4 × Fin (meshSize+1)) ⊕ (Fin 4 × Fin 5)

theorem markedCurveIndex_count : Fintype.card MarkedCurveIndex < 2^195 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  norm_num [Fintype.card_fin, meshSize, r42MeshHalfCount]

/-- A grouped family proves its coverage on the lifted frontier of the actual
marked cells. The length estimate is recorded by its speed on ([0,1]). -/
structure GroupedMarkedCurves (heights : NodeIndex → ℝ) (Q : OctadicPlacement) where
  curve : MarkedCurveIndex → ℝ → Ambient 3
  speed : ∀ i u, u ∈ Icc (0 : ℝ) 1 → ∀ v ∈ Icc (0 : ℝ) 1,
    dist (curve i u) (curve i v) ≤ 2*octadicScale Q.exponent*|u-v|
  covers : ∀ i (x : Ambient 2), x ∈ frontier (markedCell i) →
    ∃ k u, u ∈ Icc (0 : ℝ) 1 ∧ Q.place (graphLift (markedHeight heights i) x) = curve k u

/-- The actual lifted marked edges within the long-lag distance. -/
def markedEdgeNear (h : NodeIndex → ℝ) (Q : OctadicPlacement) (j : ℕ) : Set (Ambient 3) :=
  {x | ∃ i, ∃ y ∈ frontier (markedCell i),
    dist x (Q.place (graphLift (markedHeight h i) y)) < 25*octadicScale j*octadicScale Q.exponent}

/-- Cover a marked-edge neighborhood by boundary-centered balls on the
relevant portions of the grouped curves. -/
theorem long_marked_edge_cap_cover {h : NodeIndex → ℝ} {Q : OctadicPlacement}
    (curves : GroupedMarkedCurves h Q) {j : ℕ} (hj : 4 ≤ j)
    (F : Set (Ambient 3)) :
    let t := octadicScale Q.exponent
    let s := longScale j t
    ∃ caps : MarkedCurveIndex → Finset (Ambient 3),
      (∀ i z, z ∈ caps i → z ∈ F) ∧ (∀ i, ((caps i).card : ℝ) ≤ 4*t/s) ∧
      (F ∩ markedEdgeNear h Q j) ⊆ ⋃ i, ⋃ z ∈ caps i, ball z (4*s) := by
  classical
  dsimp only
  let t := octadicScale Q.exponent
  let s := longScale j t
  have hC (i : MarkedCurveIndex) := long_curve_cover (F := F) (octadicScale_pos Q.exponent)
    (show 3 ≤ j by omega) (curves.curve i) (curves.speed i)
  choose caps hF hCard hCover using hC
  refine ⟨caps, hF, hCard, ?_⟩
  rintro x ⟨hx, i, y, hy, hd⟩
  obtain ⟨k, u, hu, hEq⟩ := curves.covers i y hy
  exact mem_iUnion.mpr ⟨k, hCover k ⟨hx, u, hu, hEq ▸ hd⟩⟩


/-- A late oriented Whitney child is contained in the corresponding
marked-edge neighborhood. -/
theorem lateChildWindows_subset_markedEdgeNear (h : NodeIndex → ℝ) (Q : OctadicPlacement)
    {j : ℕ} (hj : 1 ≤ j) : lateChildWindows h Q j ⊆ markedEdgeNear h Q j := by
  rintro x ⟨i,q,hq,hLag,hWindow⟩
  obtain ⟨y,hy,hd⟩ := late_child_window_near_marked_edge h i hq hj hLag Q hWindow
  exact ⟨i,y,hy,hd⟩

/-- The long-age cap cover of the literal oriented child windows, by
boundary-centered balls for the grouped marked curves. -/
theorem long_child_cap_cover {h : NodeIndex → ℝ} {Q : OctadicPlacement}
    (curves : GroupedMarkedCurves h Q) {j : ℕ} (hj : 4 ≤ j)
    (F : Set (Ambient 3)) :
    let t := octadicScale Q.exponent
    let s := longScale j t
    ∃ caps : MarkedCurveIndex → Finset (Ambient 3),
      (∀ i z, z ∈ caps i → z ∈ F) ∧ (∀ i, ((caps i).card : ℝ) ≤ 4*t/s) ∧
      (F ∩ lateChildWindows h Q j) ⊆ ⋃ i, ⋃ z ∈ caps i, ball z (4*s) := by
  obtain ⟨caps,hF,hCount,hCover⟩ := long_marked_edge_cap_cover curves hj F
  exact ⟨caps,hF,hCount,(inter_subset_inter_right F
    (lateChildWindows_subset_markedEdgeNear h Q (by omega))).trans hCover⟩


/-- The finite root law is bounded by the whole planar entrance law. -/
theorem rootMeasure_le_planarFlux {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hD : IsOpen (horizontalRoot G)) :
    horizontalRootMeasure G ≤ planarEntranceMeasure hD := by
  apply Measure.le_iff.2
  intro A hA
  let S := A ∩ horizontalRootPatch G
  have hS : MeasurableSet S := hA.inter (measurable_horizontalRootPatch hD)
  have hEq : horizontalRootMeasure G A =
      ∫⁻ x, harmonicMeasure (horizontalRoot G) (planeEmbed x) S ∂rootStartingLaw := by
    rw [horizontalRootMeasure, Measure.restrict_apply hA,
      Measure.map_apply (measurable_rootObservation hD) hS]
    exact rootObservation_marginal hD (horizontalRoot_bounded_below hG) hS
  rw [hEq, planarEntranceMeasure_apply hD hA]
  calc
    _ ≤ ∫⁻ x, harmonicMeasure (horizontalRoot G) (planeEmbed x) A ∂rootStartingLaw :=
      lintegral_mono fun x => measure_mono inter_subset_left
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The actual long-age flux estimate on the marked-edge neighborhood. -/
theorem physical_long_marked_edge_charge {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hD : IsOpen (horizontalRoot G)) (hDc : (horizontalRoot G)ᶜ.Nonempty)
    (hCont : Continuous (planarFluxPotential (horizontalRoot G)))
    {h : NodeIndex → ℝ} {Q : OctadicPlacement} (curves : GroupedMarkedCurves h Q)
    {j : ℕ} (hj : 4 ≤ j) {A hit : Set (Ambient 3)}
    (late : hit ⊆ (frontier (horizontalRoot G) ∩
      closedBall Q.center (4*octadicScale Q.exponent)) ∩ markedEdgeNear h Q j)
    {B value : ℝ} (hB : 0 ≤ B) (hVal : 0 ≤ value)
    (outer : ∀ x ∈ closedBall Q.center (12*octadicScale Q.exponent),
      planarFluxPotential (horizontalRoot G) x ≤ B)
    (carleson : B ≤ (2:ℝ)^(3840+14*128)*value)
    (lower : octadicScale Q.exponent/640*value ≤ (horizontalRootMeasure G).real A)
    (cutoff : ∀ z ∈ frontier (horizontalRoot G) ∩ closedBall Q.center (4*octadicScale Q.exponent),
      Nonempty (UpperFluxCutoff z (4*longScale j (octadicScale Q.exponent))))
    (cones : ∀ z ∈ frontier (horizontalRoot G) ∩ closedBall Q.center (4*octadicScale Q.exponent),
      ∀ k < (j-4)/24,
        ShellCone (horizontalRoot G) z (shellRadius j (octadicScale Q.exponent) (k+1))) :
    (horizontalRootMeasure G).real hit ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure G).real A := by
  classical
  let D := horizontalRoot G
  let ν := planarEntranceMeasure hD
  let μ := horizontalRootMeasure G
  let t := octadicScale Q.exponent
  let s := longScale j t
  let F := frontier D ∩ closedBall Q.center (4*t)
  let q := (Certificate.theta : ℝ)^((j-4)/24)
  have ht : 0 < t := octadicScale_pos _
  have hs : 0 < s := longScale_pos j ht
  have hq : 0 ≤ q := pow_nonneg (by norm_num [Certificate.theta]) _
  have hup : upperHalfSpace 2 ⊆ D := subset_union_left
  have hBelow : ∀ x ∈ D, -(1/10 : ℝ) ≤ planarHeight x :=
    horizontalRoot_bounded_below hG
  obtain ⟨caps, hCap, hCard, hcover⟩ := long_marked_edge_cap_cover curves hj F
  obtain ⟨hlocFin, _⟩ := planarEntranceMeasure_distributionalFlux hD hup hBelow
  let : IsFiniteMeasureOnCompacts ν := hlocFin
  have hb (z : Ambient 3) (hz : z ∈ F) : μ.real (ball z (4*s)) ≤ (2:ℝ)^9*(4*s)*(q*B) := by
    have hb' : ∀ x ∈ closedBall z (8*t), planarFluxPotential D x ≤ B := by
      intro x hx
      apply outer
      apply mem_closedBall.mpr
      exact (dist_triangle x z Q.center).trans (by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hz.2])
    have hdecay := profile_decay_at_long_scale hD hDc hup hBelow hCont z j ht hB hb' (cones z hz)
    obtain ⟨cut⟩ := cutoff z hz
    have hcut : ν.real (ball z (4*s)) ≤ (2:ℝ)^9*(4*s)*(q*B) := by
      apply planarFlux_cap_of_cutoff hD hup hBelow hCont (mul_nonneg hq hB) cut
      intro x hx
      apply hdecay x
      rwa [show 8*s = 2*(4*s) by ring]
    apply le_trans _ hcut
    exact ENNReal.toReal_mono (measure_ball_lt_top (μ := ν)).ne
      (rootMeasure_le_planarFlux hG hD _)
  have hCurve (i : MarkedCurveIndex) :
      μ.real (⋃ z ∈ caps i, ball z (4*s)) ≤ (2:ℝ)^13*t*(q*B) := by
    calc
      _ ≤ ∑ z ∈ caps i, μ.real (ball z (4*s)) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ caps i, (2:ℝ)^9*(4*s)*(q*B) := Finset.sum_le_sum fun z hz => hb z (hCap i z hz)
      _ = ((caps i).card:ℝ)*((2:ℝ)^9*(4*s)*(q*B)) := by simp [nsmul_eq_mul]
      _ ≤ (4*t/s)*((2:ℝ)^9*(4*s)*(q*B)) := mul_le_mul_of_nonneg_right (hCard i) (by positivity)
      _ = _ := by
        field_simp
        norm_num
  have hCentral : t*B ≤ (2:ℝ)^5658*μ.real A := carleson_aperture_budget ht.le hVal carleson lower
  have hCount : (Fintype.card MarkedCurveIndex : ℝ) ≤ (2:ℝ)^195 := by
    exact_mod_cast markedCurveIndex_count.le
  let budget : ℝ := (2:ℝ)^195 * (2:ℝ)^13 * (2:ℝ)^5658
  have hBudget : budget ≤ (2:ℝ)^6000 := by
    unfold budget
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hA : 0 ≤ μ.real A := ENNReal.toReal_nonneg
  calc
    _ ≤ μ.real (⋃ i : MarkedCurveIndex, ⋃ z ∈ caps i, ball z (4*s)) :=
      measureReal_mono (late.trans hcover)
    _ ≤ ∑ i : MarkedCurveIndex, μ.real (⋃ z ∈ caps i, ball z (4*s)) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : MarkedCurveIndex, (2:ℝ)^13*t*(q*B) := Finset.sum_le_sum fun i _ => hCurve i
    _ = (Fintype.card MarkedCurveIndex:ℝ)*((2:ℝ)^13*t*(q*B)) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℝ)^195*((2:ℝ)^13*t*(q*B)) := mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = ((2:ℝ)^195*(2:ℝ)^13)*q*(t*B) := by ring
    _ ≤ ((2:ℝ)^195*(2:ℝ)^13)*q*((2:ℝ)^5658*μ.real A) :=
      mul_le_mul_of_nonneg_left hCentral (by positivity)
    _ = budget*q*μ.real A := by
      unfold budget
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBudget hq) hA


/-- For a late cylinder in one site, the explicit small-cap cover and the
actual Brownian convolution give the long-age per-site charge. The
quantitative upper-cutoff, Carleson and lower aperture inputs retain their
physical units. -/
theorem physical_long_site_charge {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hD : IsOpen (horizontalRoot G)) (hDc : (horizontalRoot G)ᶜ.Nonempty)
    (hCont : Continuous (planarFluxPotential (horizontalRoot G)))
    {h : NodeIndex → ℝ} {Q : OctadicPlacement} (curves : GroupedMarkedCurves h Q)
    {j : ℕ} (hj : 4 ≤ j) {A hit : Set (Ambient 3)}
    (late : hit ⊆ (frontier (horizontalRoot G) ∩
      closedBall Q.center (4*octadicScale Q.exponent)) ∩ lateChildWindows h Q j)
    {B value : ℝ} (hB : 0 ≤ B) (hVal : 0 ≤ value)
    (outer : ∀ x ∈ closedBall Q.center (12*octadicScale Q.exponent),
      planarFluxPotential (horizontalRoot G) x ≤ B)
    (carleson : B ≤ (2:ℝ)^(3840+14*128)*value)
    (lower : octadicScale Q.exponent/640*value ≤ (horizontalRootMeasure G).real A)
    (cutoff : ∀ z ∈ frontier (horizontalRoot G) ∩ closedBall Q.center (4*octadicScale Q.exponent),
      Nonempty (UpperFluxCutoff z (4*longScale j (octadicScale Q.exponent))))
    (cones : ∀ z ∈ frontier (horizontalRoot G) ∩ closedBall Q.center (4*octadicScale Q.exponent),
      ∀ k < (j-4)/24,
        ShellCone (horizontalRoot G) z (shellRadius j (octadicScale Q.exponent) (k+1))) :
    (horizontalRootMeasure G).real hit ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure G).real A := by
  exact physical_long_marked_edge_charge hG hD hDc hCont curves hj
    (late.trans (inter_subset_inter_right _
      (lateChildWindows_subset_markedEdgeNear h Q (by omega)))) hB hVal outer carleson lower cutoff cones

/-- At one width, summation over the disjoint site apertures charges
only the actual finite terminal root mass (M). -/
theorem physical_long_width_charge {ι : Type*} [Fintype ι] {G : Set (Ambient 3)}
    {j : ℕ} (siteHit apertures : ι → Set (Ambient 3))
    (hA : ∀ i, MeasurableSet (apertures i))
    (disjointA : Pairwise (fun i k => Disjoint (apertures i) (apertures k)))
    {L : Set (Ambient 3)} (hL : L ⊆ ⋃ i, siteHit i)
    (siteBound : ∀ i, (horizontalRootMeasure G).real (siteHit i) ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure G).real (apertures i)) :
    (horizontalRootMeasure G).real L ≤ (horizontalRootMeasure G).real univ *
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24) := by
  let μ := horizontalRootMeasure G
  let C := (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (pow_nonneg (by norm_num [Certificate.theta]) _)
  calc
    _ ≤ μ.real (⋃ i, siteHit i) := measureReal_mono hL
    _ ≤ ∑ i, μ.real (siteHit i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, C*μ.real (apertures i) := Finset.sum_le_sum fun i _ => siteBound i
    _ = C*μ.real (⋃ i, apertures i) := by
      rw [← Finset.mul_sum, measureReal_iUnion_fintype disjointA hA]
    _ ≤ C*μ.real univ := mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hC
    _ = _ := by dsimp [μ, C]; ac_rfl


private theorem c_pos : 0 < (Certificate.c : ℝ) := by
  norm_num [Certificate.c, Certificate.a, Certificate.w]

private theorem c_lt_half : (Certificate.c : ℝ) < 1/2 := by
  norm_num [Certificate.c, Certificate.a, Certificate.w]

private theorem tau_pos : 0 < (Certificate.tau : ℝ) := by
  norm_num [Certificate.tau, Certificate.eps, Certificate.delta]

private theorem coord_axis (i : ℕ) :
    (r42MeshAxis i : ℝ) = -(Certificate.c : ℝ)+(i:ℝ)*(Certificate.tau : ℝ) := by
  simp [r42MeshAxis]

private theorem point_coord0 (a b : ℝ) : (point a b).ofLp 0 = a := rfl
private theorem point_coord1 (a b : ℝ) : (point a b).ofLp 1 = b := rfl

private theorem point_coords (x : Ambient 2) : point (x.ofLp 0) (x.ofLp 1) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

noncomputable def centralLine (l : Fin 4) (i : Fin (meshSize+1)) (u : ℝ) : Ambient 2 :=
  let v := u-1/2
  let w := (i.val : ℝ)*(Certificate.tau : ℝ)
  if l = 0 then point (r42MeshAxis i.val : ℝ) v
  else if l = 1 then point v (r42MeshAxis i.val : ℝ)
  else if l = 2 then point v (v+w)
  else point v (v-w)

noncomputable def ringLine (r : Fin 4) (e : Fin 5) (u : ℝ) : Ambient 2 :=
  let c := (Certificate.c : ℝ)
  let p := c+(1/2-c)*u
  if e = 0 then ringPoint r c (2*c*u-c)
  else if e = 1 then ringPoint r (1/2) (u-1/2)
  else if e = 2 then ringPoint r p (-p)
  else if e = 3 then ringPoint r p p
  else ringPoint r p ((1/2+c)*u-c)

noncomputable def groupedPlanar (i : MarkedCurveIndex) : ℝ → Ambient 2 :=
  match i with
  | .inl (l,k) => centralLine l k
  | .inr (r,e) => ringLine r e

private theorem dist_point_sq (a b c d : ℝ) :
    dist (point a b) (point c d)^2 = (a-c)^2+(b-d)^2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, point_coord0, point_coord1, point_coord0, point_coord1]
  simp [Real.dist_eq]

private theorem ring_point_dist_sq (r : Fin 4) (a b c d : ℝ) :
    dist (ringPoint r a b) (ringPoint r c d)^2 = (a-c)^2+(b-d)^2 := by
  fin_cases r <;> simp [ringPoint, dist_point_sq] <;> ring

private theorem centralLine_speed (l : Fin 4) (i : Fin (meshSize+1)) (u v : ℝ) :
    dist (centralLine l i u) (centralLine l i v)^2 ≤ 2*(u-v)^2 := by
  fin_cases l <;> simp [centralLine, dist_point_sq] <;> nlinarith [sq_nonneg (u-v)]

private theorem ringLine_speed (r : Fin 4) (e : Fin 5) (u v : ℝ) :
    dist (ringLine r e u) (ringLine r e v)^2 ≤ 2*(u-v)^2 := by
  let c := (Certificate.c : ℝ)
  have h := sq_nonneg (u-v)
  have h0 : 0 ≤ c := c_pos.le
  have h1 : c ≤ (1/2 : ℝ) := c_lt_half.le
  have h2 : (2*c)^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have h3 : (1/2-c)^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have h4 : (1/2+c)^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  fin_cases e <;> simp [ringLine, ring_point_dist_sq] <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 h, mul_le_mul_of_nonneg_right h3 h,
      mul_le_mul_of_nonneg_right h4 h]

private theorem groupedPlanar_speed (i : MarkedCurveIndex) (u v : ℝ) :
    dist (groupedPlanar i u) (groupedPlanar i v)^2 ≤ 2*(u-v)^2 := by
  rcases i with ⟨l,k⟩ | ⟨r,e⟩
  · exact centralLine_speed l k u v
  · exact ringLine_speed r e u v

private theorem cell_coordinate_eq_axis {u : Ambient 2} {k : Fin 2} {i : Fin meshSize} {d : ℕ}
    (h : cellCoordinate k i u = (d:ℝ)) : u.ofLp k = (r42MeshAxis (i.val+d) : ℝ) := by
  rw [cellCoordinate_apply, meshCoordinate_apply, sub_eq_iff_eq_add, div_eq_iff tau_pos.ne'] at h
  rw [coord_axis, Nat.cast_add, add_mul]
  linarith only [h]

private theorem triangle_box {x : Ambient 2} {i j : Fin meshSize} {b : Bool}
    (hx : x ∈ triangleCell (i,j,b)) :
    -(1/2:ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1/2 ∧ -(1/2:ℝ) ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1/2 := by
  have h0 := hx.1
  have h1 := hx.2.1
  have bound (k : Fin 2) (m : Fin meshSize) (h : cellCoordinate k m x ∈ Icc (0:ℝ) 1) :
      -(1/2:ℝ) ≤ x.ofLp k ∧ x.ofLp k ≤ 1/2 := by
    have hlo := h.1
    have hhi := h.2
    rw [cellCoordinate_apply, meshCoordinate_apply, le_sub_iff_add_le, le_div_iff₀ tau_pos,
      zero_add] at hlo
    rw [cellCoordinate_apply, meshCoordinate_apply, sub_le_iff_le_add, div_le_iff₀ tau_pos] at hhi
    have hEnd := (r42_meshNode_inside (fun _ => ⟨m.val+1, Nat.succ_lt_succ m.isLt⟩) 0).2
    change (r42MeshAxis (m.val+1) : ℝ) ≤ (Certificate.c : ℝ) at hEnd
    rw [coord_axis, Nat.cast_add, Nat.cast_one, add_comm (m.val : ℝ) 1] at hEnd
    exact ⟨by linarith only [hlo, mul_nonneg (Nat.cast_nonneg m.val) tau_pos.le, c_lt_half],
      by linarith only [hhi, hEnd, c_lt_half]⟩
  exact ⟨(bound 0 i h0).1, (bound 0 i h0).2, (bound 1 j h1).1, (bound 1 j h1).2⟩

private theorem triangle_frontier_cases {x : Ambient 2} {i j : Fin meshSize} {b : Bool}
    (hx : x ∈ frontier (triangleCell (i,j,b))) :
    cellCoordinate 0 i x = 0 ∨ cellCoordinate 0 i x = 1 ∨
    cellCoordinate 1 j x = 0 ∨ cellCoordinate 1 j x = 1 ∨
    cellCoordinate 0 i x = cellCoordinate 1 j x := by
  by_contra! hn
  have hm : x ∈ triangleCell (i,j,b) := (triangleCell_closed _).closure_eq ▸ hx.1
  let u := cellCoordinate 0 i
  let v := cellCoordinate 1 j
  have hu : Continuous u := u.continuous_of_finiteDimensional
  have hv : Continuous v := v.continuous_of_finiteDimensional
  let openSquare := u ⁻¹' Ioo (0:ℝ) 1 ∩ v ⁻¹' Ioo (0:ℝ) 1
  have hopen : IsOpen openSquare := (isOpen_Ioo.preimage hu).inter (isOpen_Ioo.preimage hv)
  have hxS : x ∈ openSquare :=
    ⟨⟨lt_of_le_of_ne hm.1.1 (Ne.symm hn.1), lt_of_le_of_ne hm.1.2 hn.2.1⟩,
      ⟨lt_of_le_of_ne hm.2.1.1 (Ne.symm hn.2.2.1), lt_of_le_of_ne hm.2.1.2 hn.2.2.2.1⟩⟩
  apply hx.2
  cases b
  · have hop : IsOpen (openSquare ∩ {y | u y < v y}) := hopen.inter (isOpen_lt hu hv)
    apply interior_maximal _ hop
    · exact ⟨hxS, lt_of_le_of_ne hm.2.2 hn.2.2.2.2⟩
    · rintro y ⟨⟨hy0, hy1⟩, hy⟩
      exact ⟨Ioo_subset_Icc_self hy0, Ioo_subset_Icc_self hy1, hy.le⟩
  · have hop : IsOpen (openSquare ∩ {y | v y < u y}) := hopen.inter (isOpen_lt hv hu)
    apply interior_maximal _ hop
    · exact ⟨hxS, lt_of_le_of_ne hm.2.2 (Ne.symm hn.2.2.2.2)⟩
    · rintro y ⟨⟨hy0, hy1⟩, hy⟩
      exact ⟨Ioo_subset_Icc_self hy0, Ioo_subset_Icc_self hy1, hy.le⟩

private theorem central_curves_cover {x : Ambient 2} {i j : Fin meshSize} {b : Bool}
    (hx : x ∈ frontier (triangleCell (i,j,b))) :
    ∃ l k u, u ∈ Icc (0:ℝ) 1 ∧ x = centralLine l k u := by
  have hm : x ∈ triangleCell (i,j,b) := (triangleCell_closed _).closure_eq ▸ hx.1
  obtain ⟨hx0lo,hx0hi,hx1lo,hx1hi⟩ := triangle_box hm
  have hU0 : x.ofLp 0+1/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hx0lo], by linarith only [hx0hi]⟩
  have hU1 : x.ofLp 1+1/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hx1lo], by linarith only [hx1hi]⟩
  have vEdge (d : ℕ) (hd : d ≤ 1) (h : cellCoordinate 0 i x = (d:ℝ)) :
      ∃ l k u, u ∈ Icc (0:ℝ) 1 ∧ x = centralLine l k u := by
    refine ⟨0, ⟨i.val+d, by have := i.isLt; omega⟩, _, hU1, ?_⟩
    have he := cell_coordinate_eq_axis h
    simp only [centralLine, eq_self, ite_true, add_sub_cancel_right, ← he, point_coords]
  have hEdge (d : ℕ) (hd : d ≤ 1) (h : cellCoordinate 1 j x = (d:ℝ)) :
      ∃ l k u, u ∈ Icc (0:ℝ) 1 ∧ x = centralLine l k u := by
    refine ⟨1, ⟨j.val+d, by have := j.isLt; omega⟩, _, hU0, ?_⟩
    have he := cell_coordinate_eq_axis h
    simp only [centralLine, show (1:Fin 4) ≠ 0 by decide, eq_self, ite_true, ite_false,
      add_sub_cancel_right, ← he, point_coords]
  rcases triangle_frontier_cases hx with h | h | h | h | h
  · exact vEdge 0 (by decide) (by simpa using h)
  · exact vEdge 1 (by decide) (by simpa using h)
  · exact hEdge 0 (by decide) (by simpa using h)
  · exact hEdge 1 (by decide) (by simpa using h)
  · simp only [cellCoordinate_apply, meshCoordinate_apply] at h
    have he := congrArg (fun t : ℝ => t*(Certificate.tau : ℝ)) h
    simp only [sub_mul, div_mul_cancel₀ _ tau_pos.ne'] at he
    by_cases hIJ : i.val ≤ j.val
    · refine ⟨2, ⟨j.val-i.val, by have := j.isLt; omega⟩, _, hU0, ?_⟩
      have he' : x.ofLp 0+((j.val:ℝ)-i.val)*(Certificate.tau : ℝ) = x.ofLp 1 := by
        rw [sub_mul]
        linarith only [he]
      simp only [centralLine, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide,
        eq_self, ite_true, ite_false, add_sub_cancel_right, Nat.cast_sub hIJ, he', point_coords]
    · have hJI : j.val ≤ i.val := by omega
      refine ⟨3, ⟨i.val-j.val, by have := i.isLt; omega⟩, _, hU0, ?_⟩
      have he' : x.ofLp 0-((i.val:ℝ)-j.val)*(Certificate.tau : ℝ) = x.ofLp 1 := by
        rw [sub_mul]
        linarith only [he]
      simp only [centralLine, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide,
        show (3:Fin 4) ≠ 2 by decide, ite_false, add_sub_cancel_right, Nat.cast_sub hJI, he', point_coords]


private theorem ringPoint_reconstruct (r : Fin 4) (x : Ambient 2) :
    ringPoint r (ringP r x) (ringQ r x) = x := by
  fin_cases r <;> simp [ringPoint, ringP, ringQ, xCoord, yCoord, point_coords]

private theorem ring_frontier_cases {x : Ambient 2} {r : Fin 4} {b : Bool}
    (hx : x ∈ frontier (ringCell (r,b))) :
    ringP r x = (Certificate.c : ℝ) ∨ ringP r x = 1/2 ∨
    ringQ r x = -(ringP r x) ∨ ringQ r x = ringP r x ∨ ringDiagonal r x = 0 := by
  by_contra! hn
  have hm : x ∈ ringCell (r,b) := (ringCell_closed _).closure_eq ▸ hx.1
  have hx0 : Continuous (fun y : Ambient 2 => y.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hx1 : Continuous (fun y : Ambient 2 => y.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hp : Continuous (ringP r) := by
    fin_cases r
    · exact hx0
    · exact hx1
    · exact hx0.neg
    · exact hx1.neg
  have hq : Continuous (ringQ r) := by
    fin_cases r
    · exact hx1
    · exact hx0.neg
    · exact hx1.neg
    · exact hx0
  have hd : Continuous (ringDiagonal r) := by
    unfold ringDiagonal
    exact (hq.sub (continuous_const.mul (hp.sub continuous_const))).add continuous_const
  let openTrapezoid := ringP r ⁻¹' Ioo (Certificate.c:ℝ) (1/2) ∩
    ({y | -(ringP r y) < ringQ r y} ∩ {y | ringQ r y < ringP r y})
  have hOpen : IsOpen openTrapezoid := (isOpen_Ioo.preimage hp).inter
    ((isOpen_lt hp.neg hq).inter (isOpen_lt hq hp))
  have hX : x ∈ openTrapezoid :=
    ⟨⟨lt_of_le_of_ne hm.1 (Ne.symm hn.1), lt_of_le_of_ne hm.2.1 hn.2.1⟩,
      lt_of_le_of_ne hm.2.2.1 (Ne.symm hn.2.2.1), lt_of_le_of_ne hm.2.2.2.1 hn.2.2.2.1⟩
  apply hx.2
  cases b
  · have hop : IsOpen (openTrapezoid ∩ {y | 0 < ringDiagonal r y}) :=
      hOpen.inter (isOpen_lt continuous_const hd)
    apply interior_maximal _ hop
    · exact ⟨hX, lt_of_le_of_ne hm.2.2.2.2 (Ne.symm hn.2.2.2.2)⟩
    · rintro y ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩
      exact ⟨h0.le, h1.le, h2.le, h3.le, h4.le⟩
  · have hop : IsOpen (openTrapezoid ∩ {y | ringDiagonal r y < 0}) :=
      hOpen.inter (isOpen_lt hd continuous_const)
    apply interior_maximal _ hop
    · exact ⟨hX, lt_of_le_of_ne hm.2.2.2.2 hn.2.2.2.2⟩
    · rintro y ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩
      exact ⟨h0.le, h1.le, h2.le, h3.le, h4.le⟩

private theorem ring_curves_cover {x : Ambient 2} {r : Fin 4} {b : Bool}
    (hx : x ∈ frontier (ringCell (r,b))) :
    ∃ k u, u ∈ Icc (0:ℝ) 1 ∧ x = ringLine r k u := by
  have hm : x ∈ ringCell (r,b) := (ringCell_closed _).closure_eq ▸ hx.1
  let c := (Certificate.c : ℝ)
  let p := ringP r x
  let q := ringQ r x
  have hp : c ≤ p ∧ p ≤ 1/2 := ⟨hm.1, hm.2.1⟩
  have hq : -p ≤ q ∧ q ≤ p := ⟨hm.2.2.1, hm.2.2.2.1⟩
  have hd : 0 < 1/2-c := sub_pos.mpr c_lt_half
  let u := (p-c)/(1/2-c)
  have hU : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hp.1) hd.le, (div_le_one hd).2 (by linarith only [hp.2])⟩
  have hu : c+(1/2-c)*u = p := by
    dsimp [u]
    rw [mul_comm (1/2-c), div_mul_cancel₀ _ hd.ne']
    ring
  have he : x = ringPoint r p q := (ringPoint_reconstruct r x).symm
  rcases ring_frontier_cases hx with h | h | h | h | h
  · change p = c at h
    let w := (q+c)/(2*c)
    have hc : 0 < 2*c := mul_pos (by norm_num) c_pos
    have hw0 : w ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hq.1,h]) hc.le,
        (div_le_one hc).2 (by linarith only [hq.2,h])⟩
    have hw : 2*c*w-c = q := by
      dsimp [w]
      rw [mul_comm (2*c), div_mul_cancel₀ _ hc.ne']
      ring
    refine ⟨0, w, hw0, ?_⟩
    change x = ringPoint r c (2*c*w-c)
    rw [hw, ← h]
    exact he
  · change p = 1/2 at h
    refine ⟨1, q+1/2, ⟨by linarith only [hq.1,h], by linarith only [hq.2,h]⟩, ?_⟩
    change x = ringPoint r (1/2) (q+1/2-1/2)
    rw [add_sub_cancel_right, ← h]
    exact he
  · change q = -p at h
    refine ⟨2, u, hU, ?_⟩
    change x = ringPoint r (c+(1/2-c)*u) (-(c+(1/2-c)*u))
    rw [hu, ← h]
    exact he
  · change q = p at h
    refine ⟨3, u, hU, ?_⟩
    change x = ringPoint r (c+(1/2-c)*u) (c+(1/2-c)*u)
    rw [hu]
    calc
      _ = ringPoint r p q := he
      _ = _ := by rw [h]
  · change q-((1/2+c)/(1/2-c))*(p-c)+c = 0 at h
    have hDiag : (1/2+c)*u-c = q := by
      dsimp [u]
      have heq : (1/2+c)*((p-c)/(1/2-c)) = ((1/2+c)/(1/2-c))*(p-c) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      rw [heq]
      linarith only [h]
    refine ⟨4, u, hU, ?_⟩
    change x = ringPoint r (c+(1/2-c)*u) ((1/2+c)*u-c)
    rw [hu, hDiag]
    exact he

private theorem grouped_planar_cover (i : FacetIndex) {x : Ambient 2} (hx : x ∈ frontier (markedCell i)) :
    ∃ k u, u ∈ Icc (0:ℝ) 1 ∧ x = groupedPlanar k u := by
  rcases i with i | ⟨r,b⟩
  · obtain ⟨l, k, u, hu, he⟩ := central_curves_cover hx
    exact ⟨.inl (l,k), u, hu, he⟩
  · obtain ⟨k, u, hu, he⟩ := ring_curves_cover hx
    exact ⟨.inr (r,k), u, hu, he⟩

def graphPoint (f : Ambient 2 → ℝ) (x : Ambient 2) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc x.ofLp (f x))

private theorem graphPoint_dist_sq (f : Ambient 2 → ℝ) (x y : Ambient 2) :
    dist (graphPoint f x) (graphPoint f y)^2 = dist x y ^ 2 + (f x-f y)^2 := by
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_castSucc]
  have hcoord (w : Ambient 2) (k : Fin 2) : (graphPoint f w).ofLp k.castSucc = w.ofLp k := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) w.ofLp (f w) k.castSucc = w.ofLp k
    exact Fin.snoc_castSucc _ _ _
  have htop (w : Ambient 2) : (graphPoint f w).ofLp 2 = f w := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) w.ofLp (f w) (Fin.last 2) = f w
    exact Fin.snoc_last _ _
  simp [hcoord, htop, Real.dist_eq]

/-- Lift the literal horizontal, vertical, diagonal and flat-ring
segments to the matching rounded graph. Its global slope bound implies
the physical speed bound (2t) for every grouped curve. -/
noncomputable def groupedCurves_of_marked_graph (h : NodeIndex → ℝ) (Q : OctadicPlacement)
    (f : Ambient 2 → ℝ)
    (graph_eq : ∀ i x, x ∈ markedCell i → f x = markedHeight h i x)
    (slope : ∀ x y, |f x - f y| ≤ (13/16 : ℝ)*dist x y) :
    GroupedMarkedCurves h Q where
  curve i u := Q.place (graphPoint f (groupedPlanar i u))
  speed i u _ v _ := by
    let x := groupedPlanar i u
    let y := groupedPlanar i v
    have hd : dist (graphPoint f x) (graphPoint f y) ≤ 2*|u-v| := by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [graphPoint_dist_sq, mul_pow, sq_abs]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (slope x y) 2
      rw [sq_abs, mul_pow] at hsq
      change dist x y^2 + (f x-f y)^2 ≤ 2^2*(u-v)^2
      nlinarith only [hsq, groupedPlanar_speed i u v, sq_nonneg (u-v)]
    change dist (Q.place (graphPoint f x)) (Q.place (graphPoint f y)) ≤ _
    rw [Q.dist_place, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (octadicScale_pos _).le
  covers i x hx := by
    obtain ⟨k, u, hu, he⟩ := grouped_planar_cover i hx
    have hClosed : IsClosed (markedCell i) := by
      rcases i with i | i
      · exact triangleCell_closed i
      · exact ringCell_closed i
    have hf := graph_eq i x (hClosed.closure_eq ▸ hx.1)
    refine ⟨k, u, hu, ?_⟩
    rw [← he]
    change Q.place (WithLp.toLp 2 (Fin.snoc x.ofLp (markedHeight h i x))) =
      Q.place (WithLp.toLp 2 (Fin.snoc x.ofLp (f x)))
    rw [hf]


/-- The canonical curve family of the rounded R42 graph. The prescribed
global slope bound is the only analytic input to this geometric grouping. -/
noncomputable def roundedProfileGroupedCurves
    (Q : OctadicPlacement) (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered)
    (hslope : ∀ x y,
      |(roundedProfile tapered hn hz).height x - (roundedProfile tapered hn hz).height y| ≤
        (13/16 : ℝ)*dist x y) :
    GroupedMarkedCurves (roundedNodeHeight tapered) Q :=
  groupedCurves_of_marked_graph _ Q (roundedProfile tapered hn hz).height (fun i x hx => by
    let P := roundedProfile tapered hn hz
    let k := profileIndex (.inl i)
    have hxP : x ∈ P.cell k := by
      change x ∈ (nodalProfile (roundedNodeHeight tapered) _ _).cell (profileIndex (.inl i))
      rwa [nodalProfile_cell]
    exact (P.height_eq hxP).trans (by
      change profileAffineHeight (roundedNodeHeight tapered) (profileIndex.symm (profileIndex (.inl i))) x = _
      rw [profileIndex.symm_apply_apply]
      rfl)) hslope


private theorem closedCover_line_bound {ι : Type*} [Finite ι] (cell : ι → Set ℝ)
    (hClosed : ∀ y, IsClosed (cell y)) (g : ℝ → ℝ) (hg : Continuous g)
    {C : ℝ} (hCover : ∀ u ∈ Icc (0:ℝ) 1, ∃ i, u ∈ cell i)
    (hSlope : ∀ i, ∀ u ∈ cell i, ∀ v ∈ cell i, |g u-g v| ≤ C*|u-v|) :
    |g 1-g 0| ≤ C := by
  let E : Set ℝ := Icc 0 1 ∩ {u | |g u-g 0| ≤ C*u}
  have hE : IsCompact E := isCompact_Icc.inter_right
    (isClosed_le ((hg.sub continuous_const).abs) (continuous_const.mul continuous_id))
  have hZero : (0:ℝ) ∈ E := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    change |g 0-g 0| ≤ C*0
    simp
  obtain ⟨s, hs, hMax⟩ := hE.exists_isMaxOn ⟨0, hZero⟩ continuous_id.continuousOn
  have hs1 : s = 1 := by
    by_contra hne
    have hsLt : s < 1 := lt_of_le_of_ne hs.1.2 hne
    have ha : ∀ᶠ u in 𝓝[>] s, s < u := self_mem_nhdsWithin
    have hb : ∀ᶠ u in 𝓝[>] s, u < 1 := nhdsWithin_le_nhds (Iio_mem_nhds hsLt)
    have hI : ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s 1 := ha.and hb
    have hCell : ∃ i, ∃ᶠ u in 𝓝[>] s, u ∈ cell i := by
      apply frequently_exists.mp
      apply Eventually.frequently
      exact hI.mono fun u hu => hCover u ⟨hs.1.1.trans hu.1.le, hu.2.le⟩
    obtain ⟨i, hi⟩ := hCell
    have hsCell : s ∈ cell i := (hClosed i).mem_of_frequently_of_tendsto hi nhdsWithin_le_nhds
    obtain ⟨u, huCell, hu⟩ := (hi.and_eventually hI).exists
    have hsu := hSlope i u huCell s hsCell
    rw [abs_of_pos (sub_pos.mpr hu.1)] at hsu
    have hT : |g u-g 0| ≤ |g u-g s|+|g s-g 0| := by
      rw [show g u-g 0 = (g u-g s)+(g s-g 0) by ring]
      exact abs_add_le _ _
    have hGood : |g u-g 0| ≤ C*u := by
      have hS : |g s-g 0| ≤ C*s := hs.2
      linarith only [hT, hsu, hS]
    exact hu.1.not_ge (hMax ⟨⟨hs.1.1.trans hu.1.le, hu.2.le⟩, hGood⟩)
  have hAt1 : |g 1-g 0| ≤ C*1 := hs1 ▸ hs.2
  simpa only [mul_one] using hAt1

/-- A finite closed cap cellulation inherits its local slope bound
globally, by restricting to each straight planar line segment. -/
theorem capProfile_slope_of_cells (P : CapProfile) {L : ℝ}
    (hSlope : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i,
      |P.height x-P.height y| ≤ L*dist x y) :
    ∀ x y, |P.height x-P.height y| ≤ L*dist x y := by
  intro x y
  let l : ℝ →ᵃ[ℝ] Ambient 2 := AffineMap.lineMap x y
  have hl : Continuous l := l.continuous_of_finiteDimensional
  let g := P.height ∘ l
  have hg : Continuous g := P.continuous_height.comp hl
  have hdist (u v : ℝ) : dist (l u) (l v) = |u-v| * dist x y := by
    have hEq : l u-l v = (u-v) • (y-x) := by
      simp only [l, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, sub_smul]
    rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x]
  have H := closedCover_line_bound (fun i => l ⁻¹' P.cell i)
    (fun i => (P.closedCell i).preimage hl) g hg (C := L*dist x y)
    (fun u _ => P.exists_cell (l u)) (fun i u hu v hv => by
      have h := hSlope i (l u) hu (l v) hv
      rw [hdist u v] at h
      change |P.height (l u)-P.height (l v)| ≤ _
      convert h using 1
      ring)
  simpa only [g, Function.comp_apply, l, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, abs_sub_comm (P.height y)] using H

/-- Group the literal R42 graph using only its triangular facet slope
bounds. The ring and exterior cells are flat, and the global slope
follows from the finite closed cellulation. -/
noncomputable def roundedProfileGroupedCurves_of_triangle_slopes
    (Q : OctadicPlacement) (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered)
    (hslope : ∀ i, ∀ x ∈ triangleCell i, ∀ y ∈ triangleCell i,
      |(roundedProfile tapered hn hz).height x - (roundedProfile tapered hn hz).height y| ≤
        (13/16 : ℝ)*dist x y) :
    GroupedMarkedCurves (roundedNodeHeight tapered) Q :=
  roundedProfileGroupedCurves Q tapered hn hz (capProfile_slope_of_cells _ (by
    let P := roundedProfile tapered hn hz
    intro i x hx y hy
    let n := profileIndex.symm i
    rcases hnI : n with (triangle | ring) | exterior
    · have hX : x ∈ profileCell n := hx
      have hY : y ∈ profileCell n := hy
      rw [hnI] at hX hY
      exact hslope triangle x hX y hY
    · have heX : P.height x = 0 := (P.height_eq hx).trans (by
        change profileAffineHeight (roundedNodeHeight tapered) n x = 0
        rw [hnI]
        rfl)
      have heY : P.height y = 0 := (P.height_eq hy).trans (by
        change profileAffineHeight (roundedNodeHeight tapered) n y = 0
        rw [hnI]
        rfl)
      change |P.height x-P.height y| ≤ _
      rw [heX, heY, sub_self, abs_zero]
      positivity
    · have heX : P.height x = 0 := (P.height_eq hx).trans (by
        change profileAffineHeight (roundedNodeHeight tapered) n x = 0
        rw [hnI]
        rfl)
      have heY : P.height y = 0 := (P.height_eq hy).trans (by
        change profileAffineHeight (roundedNodeHeight tapered) n y = 0
        rw [hnI]
        rfl)
      change |P.height x-P.height y| ≤ _
      rw [heX, heY, sub_self, abs_zero]
      positivity))


/-- The exterior corkscrew hypothesis supplies continuity of the actual
root planar-flux profile across the terminal boundary. -/
theorem continuous_rootProfile_of_exteriorCorkscrews {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hD : IsOpen (horizontalRoot G))
    (holes : HasExteriorCorkscrews (horizontalRoot G)) :
    Continuous (planarFluxPotential (horizontalRoot G)) := by
  apply continuous_planarFluxPotential_of_exteriorBalls hD subset_union_left
    (horizontalRoot_bounded_below hG)
  obtain ⟨a, ha, h⟩ := holes
  intro x hx
  obtain ⟨r, hr, h⟩ := h x hx
  exact ⟨a, r/2, ha, half_pos hr, fun s hs hsr => h s hs (hsr.trans_lt (half_lt_self hr))⟩

/-- The long-age bound in the extended-real measure normalization used
by the last-activation summation. -/
theorem physical_long_width_charge_measure {ι : Type*} [Fintype ι] {G : Set (Ambient 3)}
    {j : ℕ} (siteHit apertures : ι → Set (Ambient 3))
    (hA : ∀ i, MeasurableSet (apertures i))
    (disjointA : Pairwise (fun i k => Disjoint (apertures i) (apertures k)))
    {L : Set (Ambient 3)} (hL : L ⊆ ⋃ i, siteHit i)
    (siteBound : ∀ i, (horizontalRootMeasure G).real (siteHit i) ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure G).real (apertures i)) :
    horizontalRootMeasure G L ≤ horizontalRootMeasure G univ *
      ((2:ℝ≥0∞)^6000*(ENNReal.ofReal (Certificate.theta : ℝ))^((j-4)/24)) := by
  have hθ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
  have he := ENNReal.ofReal_le_ofReal (physical_long_width_charge siteHit apertures hA disjointA hL siteBound)
  simp only [measureReal_def] at he
  rw [ENNReal.ofReal_toReal (measure_ne_top _ L),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ univ), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_pow hθ, ENNReal.ofReal_ofNat, mul_assoc] at he
  exact he

end ABG4.PhysicalLongLag
