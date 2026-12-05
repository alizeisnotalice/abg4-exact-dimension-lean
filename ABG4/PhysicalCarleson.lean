module

public import ABG4.PhysicalLongLag
public import Harmonic.QuantitativeCap3

@[expose] public section
namespace ABG4.PhysicalCarleson
open Set Metric Filter MeasureTheory Harmonic PhysicalLongLag PhysicalStage SixFaces
open scoped ENNReal Topology Laplacian

/-- At a boundary-centered sphere the translated physical cone excludes
the same lower cap as the standard axial chart. -/
theorem survival_eighth_of_shellCone_of_cap_mass {D : Set (Ambient 3)} (hD : IsOpen D)
    {z p : Ambient 3} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ D) (hpClose : dist p z ≤ R/8) (hCone : ShellCone D z (2*R))
    {m : ℝ≥0∞} (hm : m ≠ ⊤) (hMass : ∀ p', ‖p'‖ ≤ R/8 →
      m ≤ harmonicMeasure (ball 0 R) p' (lowerCapRadius3 R)) :
    harmonicMeasure (D ∩ ball z R) p D ≤ 1-m := by
  obtain ⟨a, _, L, hApex, hIncl⟩ := hCone
  let e := exitSimilarity z (show 0 < (1:ℝ) by norm_num) L.symm
  let C := e '' lowerCapRadius3 R
  let p' := e.symm p
  have hE (x : Ambient 3) : e x = z+L.symm x := by
    change z+(1:ℝ) • L.symm x = _
    simp
  have hDist (x : Ambient 3) : dist (e x) z = ‖x‖ := by
    rw [hE, dist_eq_norm, add_comm, add_sub_cancel_right, L.symm.norm_map]
  have hPCR : ‖p'‖ ≤ R/8 := by
    rw [← hDist, Homeomorph.apply_symm_apply]
    exact hpClose
  have hB : e '' ball 0 R = ball z R := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [mem_ball, hDist]
      rwa [mem_ball, dist_zero_right] at hq
    · intro hx
      refine ⟨e.symm x, ?_,e.apply_symm_apply x⟩
      rw [mem_ball, dist_zero_right, ← hDist, Homeomorph.apply_symm_apply]
      exact mem_ball.mp hx
  have hCapMass : m ≤ harmonicMeasure (ball z R) p C := by
    have h := harmonicMeasure_similarity_apply_image z (r := 1) (by norm_num) L.symm
      (show IsOpen (ball (0:Ambient 3) R) from isOpen_ball) (measurableSet_lowerCapRadius3 R) p'
    change harmonicMeasure (e '' ball 0 R) (e p') C = _ at h
    rw [hB, Homeomorph.apply_symm_apply] at h
    exact (hMass _ hPCR).trans_eq h.symm
  have hCapSphere : C ⊆ sphere z R := by
    rintro _ ⟨q,hq,rfl⟩
    rw [mem_sphere, hDist]
    exact mem_sphere_zero_iff_norm.mp hq.1
  have hCapExt : C ⊆ Dᶜ := by
    rintro _ ⟨q,hq,rfl⟩ hIn
    have hQ : ‖q‖ = R := mem_sphere_zero_iff_norm.mp hq.1
    have hQz : q.ofLp 2 ≤ -(7/10:ℝ)*R := hq.2
    have hδ : dist z a ≤ R/100 := by
      refine hApex.trans ?_
      calc
        _ = (2*octadicScale 24)*R := by ring
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_right (by norm_num [octadicScale]) hR.le :
            (2*octadicScale 24)*R ≤ (1/100)*R) |>.trans_eq (by ring)
    have hEq : L (e q)-L a = (L z-L a)+q := by
      rw [hE, map_add, L.apply_symm_apply]
      abel
    have hCoord : (L z-L a).ofLp 2 ≤ R/100 := by
      have h1 := PiLp.dist_apply_le (L z) (L a) 2
      rw [L.dist_map, Real.dist_eq] at h1
      exact ((le_abs_self _).trans h1).trans hδ
    have hBound : (L (e q)-L a).ofLp 2 ≤ -(69/100:ℝ)*R := by
      rw [hEq]
      change (L z-L a).ofLp 2+q.ofLp 2 ≤ _
      linarith only [hCoord,hQz]
    have hDist' : dist (L (e q)) (L a) ≤ (101/100:ℝ)*R := by
      rw [L.dist_map]
      have h := dist_triangle (e q) z a
      rw [hDist, hQ] at h
      linarith only [h,hδ]
    have hBall : e q ∈ ball z (2*R) := by
      rw [mem_ball, hDist, hQ]
      linarith
    have hSlope := (hIncl ⟨hIn,hBall⟩).1
    change -(16/25:ℝ)*dist (L (e q)) (L a) ≤ (L (e q)-L a).ofLp 2 at hSlope
    linarith only [hBound,hDist',hSlope,hR]
  have hpB : p ∈ ball z R := mem_ball.mpr (hpClose.trans_lt (by linarith))
  let V := D ∩ ball z R
  let μ := harmonicMeasure V p
  let ν := harmonicMeasure (ball z R) p
  let S := D ∩ sphere z R
  have hV : IsOpen V := hD.inter isOpen_ball
  have hPV : p ∈ V := ⟨hp,hpB⟩
  have hSb : MeasurableSet S := hD.measurableSet.inter isClosed_sphere.measurableSet
  have hCMeas : MeasurableSet C := e.measurableEmbedding.measurableSet_image'
    (measurableSet_lowerCapRadius3 R)
  have hSupp : ∀ᵐ y ∂μ, y ∈ frontier V :=
    ae_iff.mpr (harmonicMeasure_frontier_compl hV hPV)
  have hEq : μ D = μ S := by
    apply measure_congr
    filter_upwards [hSupp] with y hy
    refine ⟨fun hyD => ⟨hyD,?_⟩,fun h => h.1⟩
    have hClo := closure_mono (inter_subset_right : V ⊆ ball z R) hy.1
    have hCL := mem_closedBall.mp (closure_ball_subset_closedBall hClo)
    have hyNo := hy.2
    rw [hV.interior_eq] at hyNo
    have hNo : y ∉ ball z R := fun h => hyNo ⟨hyD,h⟩
    exact mem_sphere.mpr (le_antisymm hCL (le_of_not_gt fun h => hNo (mem_ball.mpr h)))
  have hComparison : μ S ≤ ν S :=
    harmonicMeasure_le_of_target_subset_compl p hV isOpen_ball inter_subset_right
      (fun x => euclideanWiener_ae_finiteExit (by decide) x isBounded_ball) hSb
      (fun x hx hxB => (ne_of_lt (mem_ball.mp hxB)) (mem_sphere.mp hx.2))
  have hν : IsProbabilityMeasure ν := harmonicMeasure_isProbabilityMeasure (by decide)
    p isOpen_ball isBounded_ball
  have hPartition : ν Cᶜ + ν C = 1 := by
    rw [add_comm, measure_add_measure_compl hCMeas, measure_univ]
  have hSC : S ⊆ Cᶜ := fun x hx hC => hCapExt hC hx.1
  have hBudget : μ D + m ≤ 1 := by
    calc
      _ ≤ ν Cᶜ + ν C :=
        add_le_add (hEq.trans_le (hComparison.trans (measure_mono hSC))) hCapMass
      _ = _ := hPartition
  exact ENNReal.le_sub_of_add_le_left hm (by simpa [add_comm] using hBudget)

/-- The initial lower-cap certificate gives a survival factor of 398/405. -/
theorem survival_eighth_of_shellCone {D : Set (Ambient 3)} (hD : IsOpen D)
    {z p : Ambient 3} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ D) (hpClose : dist p z ≤ R/8) (hCone : ShellCone D z (2*R)) :
    harmonicMeasure (D ∩ ball z R) p D ≤ ENNReal.ofReal (398/405) := by
  have hRest : (1:ℝ≥0∞) - ENNReal.ofReal (7/405) = ENNReal.ofReal (398/405) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 7/405)]
    congr 1
    norm_num
  rw [← hRest]
  exact survival_eighth_of_shellCone_of_cap_mass hD hR hp hpClose hCone
    ENNReal.ofReal_ne_top (fun _ ↦ harmonicMeasure_lowerCapRadius3 hR)

/-- A physical path starting at clearance (d) yields a point within
(9d) where the profile grows by at least (65/64). The sphere of radius
(8d) uses the concrete translated cone at radius (16d). -/
theorem planar_profile_growth_of_shellCone {D : Set (Ambient 3)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    {p : Ambient 3} (hp : p ∈ D) (hPositive : 0 < planarFluxPotential D p)
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r) :
    ∃ y ∈ D, dist y p ≤ 9*infDist p Dᶜ ∧ (65/64:ℝ)*planarFluxPotential D p ≤ planarFluxPotential D y := by
  let d := infDist p Dᶜ
  have hd : 0 < d :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mp (notMem_compl_iff.mpr hp)
  have hProper : D ≠ univ := fun h => hDc.elim fun x hx => hx (h ▸ mem_univ x)
  obtain ⟨z, hz, hzp⟩ := exists_mem_frontier_infDist_compl_eq_dist hp hProper
  change d = dist p z at hzp
  let R := 8*d
  have hR : 0 < R := by dsimp [R]; positivity
  have hpClose : dist p z ≤ R/8 := by rw [← hzp]; dsimp [R]; linarith
  let V := D ∩ ball z R
  let μ := harmonicMeasure V p
  let u := planarFluxPotential D
  have hV : IsOpen V := hD.inter isOpen_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hpV : p ∈ V := ⟨hp, mem_ball.mpr (hpClose.trans_lt (by linarith))⟩
  let : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) p hV hVb
  have hMean : u p = ∫ x, u x ∂μ := by
    apply integral_harmonicMeasure_eq_of_laplacian_zero_on (by decide) hD hDc hV hVb
      inter_subset_left hpV hCont (planarFluxPotential_nonneg hD hUp hBelow)
      ((contDiffOn_planarFluxPotential hD hUp hBelow).of_le (by simp))
    intro x hx
    exact (harmonicOnNhd_planarFluxPotential hD hUp hBelow x hx).2.eq_of_nhds
  have hSurvive : μ D ≤ ENNReal.ofReal (398/405) :=
    survival_eighth_of_shellCone hD hR hp hpClose (hCone z hz _ (by positivity))
  have hProc : ∃ y ∈ D ∩ closedBall z R, (65/64:ℝ)*u p ≤ u y := by
    by_contra! hNo
    have hSupport : ∀ᵐ y ∂μ, y ∈ closedBall z R := by
      exact (ae_iff.mpr (harmonicMeasure_frontier_compl hV hpV)).mono fun y hy =>
        (isClosed_closedBall.closure_subset_iff.mpr (inter_subset_right.trans ball_subset_closedBall))
          (frontier_subset_closure hy)
    have hInt : Integrable (D.indicator fun _ => (65/64:ℝ)*u p) μ :=
      (integrable_const _).indicator hD.measurableSet
    have hLe : u ≤ᵐ[μ] D.indicator (fun _ => (65/64:ℝ)*u p) := by
      filter_upwards [hSupport] with y hy
      by_cases hyD : y ∈ D
      · simpa only [Pi.le_def, indicator_of_mem hyD] using (hNo y ⟨hyD,hy⟩).le
      · simp only [indicator_of_notMem hyD, show u y = 0 from
          planarFluxPotential_eq_zero_of_notMem hD hyD, le_refl]
    have hEstimate : u p ≤ (65/64:ℝ)*u p * μ.real D := by
      have h := integral_mono_of_nonneg (Eventually.of_forall
        (planarFluxPotential_nonneg hD hUp hBelow)) hInt hLe
      rw [integral_indicator hD.measurableSet, setIntegral_const, smul_eq_mul, mul_comm] at h
      exact hMean.le.trans h
    have hReal : μ.real D ≤ 398/405 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSurvive).trans_eq (ENNReal.toReal_ofReal (by norm_num))
    have h := hEstimate.trans (mul_le_mul_of_nonneg_left hReal (by positivity))
    linarith only [h,hPositive]
  obtain ⟨y,⟨hy,hyB⟩, hGrow⟩ := hProc
  refine ⟨y,hy,?_,hGrow⟩
  have hxy := dist_triangle y z p
  rw [dist_comm z p,← hzp] at hxy
  have hyz := mem_closedBall.mp hyB
  dsimp [R] at hyz
  linarith only [hxy,hyz]

private theorem growth_space_constant :
    ((9000/8999:ℝ)^128) ≤ 65/64 := by
  have h : ((9000/8999:ℚ)^128) ≤ 65/64 := by decide +kernel
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  exact hR

/-- The concrete Carleson growth argument with the manuscript Harnack
envelope. The geometric sequence of clearances uses (8999/9000), so the
whole sequence stays in the double ball before forcing a contradiction. -/
theorem planar_profile_carleson3840 {D : Set (Ambient 3)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (o cork : Ambient 3) {r : ℝ} (hr : 0 < r)
    (hcork : 0 < planarFluxPotential D cork)
    (hHar : ∀ x ∈ D ∩ closedBall o (2*r),
      planarFluxPotential D x ≤ (2:ℝ)^1664 * max 1 ((r/infDist x Dᶜ)^128) *
        planarFluxPotential D cork) :
    ∀ x ∈ closedBall o r, planarFluxPotential D x ≤ (2:ℝ)^3840 * planarFluxPotential D cork := by
  let u := planarFluxPotential D
  let C : ℝ := (2:ℝ)^3840*u cork
  let ratio : ℝ := 8999/9000
  let δ : ℝ := r/(2:ℝ)^17
  let M : ℝ := 9*δ/(1-ratio)
  have hRatio : 0 < ratio := by norm_num [ratio]
  have hRatio₁ : ratio < 1 := by norm_num [ratio]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; exact mul_pos (by positivity) hcork
  have hM : 0 ≤ M := div_nonneg (by positivity) (sub_nonneg.mpr hRatio₁.le)
  have hMr : M ≤ r := by
    have hh : (9:ℝ)/(2^17*(1-8999/9000)) ≤ 1 := by norm_num
    have he : M = (9/(2^17*(1-8999/9000)))*r := by
      dsimp [M,δ,ratio]
      ring
    exact he.le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hr.le)
  have hClear (j : ℕ) {x : Ambient 3} (hx : x ∈ D ∩ closedBall o (2*r))
      (hClear : δ*ratio^j ≤ infDist x Dᶜ) : u x ≤ C*(65/64:ℝ)^j := by
    have hRise : 0 < δ*ratio^j := by positivity
    have hRat : r/infDist x Dᶜ ≤ (2:ℝ)^17 * (9000/8999:ℝ)^j := by
      calc
        _ ≤ r/(δ*ratio^j) := div_le_div_of_nonneg_left hr.le hRise hClear
        _ = _ := by
          dsimp [δ,ratio]
          rw [show (9000/8999:ℝ) = (8999/9000)⁻¹ by norm_num,
            inv_pow, ← div_eq_mul_inv]
          have hp : (8999/9000:ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hr.ne',hp]
    have hBase : (1:ℝ) ≤ (2:ℝ)^17*((9000/8999:ℝ)^j) := by
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9000/8999))
    have hP : (max 1 ((r/infDist x Dᶜ)^128)) ≤
        (2:ℝ)^(17*128) * (65/64:ℝ)^j := by
      have hPow := pow_le_pow_left₀ (div_nonneg hr.le infDist_nonneg) hRat 128
      have he : (((2:ℝ)^17)*((9000/8999:ℝ)^j))^128 =
          (2:ℝ)^(17*128) * ((9000/8999:ℝ)^128)^j := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm j 128]
      have hT : 1 ≤ (((2:ℝ)^17)*((9000/8999:ℝ)^j))^128 := one_le_pow₀ hBase
      exact (max_le hT hPow).trans (he.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) growth_space_constant j) (by positivity)))
    calc
      _ ≤ (2:ℝ)^1664 * max 1 ((r/infDist x Dᶜ)^128) * u cork := hHar x hx
      _ ≤ (2:ℝ)^1664 * ((2:ℝ)^(17*128)*(65/64:ℝ)^j) * u cork :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hcork.le
      _ = ((2:ℝ)^1664*(2:ℝ)^(17*128))*u cork*(65/64:ℝ)^j := by
        ac_rfl
      _ = _ := by rw [← pow_add]
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall o (2*r)).exists_isMaxOn
    ⟨o,mem_closedBall_self (by positivity)⟩ hCont.continuousOn
  intro x hx
  by_cases hXD : x ∈ D
  · by_contra! hLarge
    have hSeq (j : ℕ) : ∃ y ∈ D, dist y o ≤ r+M*(1-ratio^j) ∧
        C*(65/64:ℝ)^j < u y := by
      induction j with
      | zero => exact ⟨x,hXD,by simpa using mem_closedBall.mp hx,by simpa using hLarge⟩
      | succ j ih =>
        obtain ⟨y,hy,hyDist,hyLarge⟩ := ih
        have hPow0 : 0 ≤ ratio^j := by positivity
        have hPow1 : ratio^j ≤ 1 := pow_le_one₀ hRatio.le hRatio₁.le
        have hBall : y ∈ closedBall o (2*r) := mem_closedBall.mpr (hyDist.trans (by
          have h := mul_le_mul_of_nonneg_left (show 1-ratio^j ≤ 1 by linarith) hM
          linarith only [hMr,h]))
        have hSmall : infDist y Dᶜ < δ*ratio^j :=
          lt_of_not_ge (fun h => (not_le_of_gt hyLarge) (hClear j ⟨hy,hBall⟩ h))
        have hyPos : 0 < u y := lt_trans (by positivity) hyLarge
        obtain ⟨w,hw,hwDist,hwVal⟩ :=
          planar_profile_growth_of_shellCone hD hDc hUp hBelow hCont hy hyPos hCone
        have hIdentity : M*(1-ratio) = 9*δ := div_mul_cancel₀ _ (sub_pos.mpr hRatio₁).ne'
        refine ⟨w,hw,?_,?_⟩
        · calc
            _ ≤ dist w y+dist y o := dist_triangle ..
            _ ≤ 9*(δ*ratio^j)+(r+M*(1-ratio^j)) :=
              add_le_add (hwDist.trans (mul_le_mul_of_nonneg_left hSmall.le (by norm_num))) hyDist
            _ = _ := by rw [← mul_assoc, ← hIdentity, pow_succ]; ring
        · calc
            _ = (65/64:ℝ)*(C*(65/64:ℝ)^j) := by
              rw [show (65/64:ℝ)^(j+1) = (65/64:ℝ)^j*(65/64:ℝ) from pow_succ _ _]
              ac_rfl
            _ < (65/64:ℝ)*u y := mul_lt_mul_of_pos_left hyLarge (by norm_num)
            _ ≤ _ := hwVal
    have hT : Tendsto (fun j : ℕ => C*(65/64:ℝ)^j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hC
    obtain ⟨j,hj⟩ := (hT.eventually (eventually_gt_atTop (u z))).exists
    obtain ⟨y,_,hyDist,hyLarge⟩ := hSeq j
    have hPow0 : 0 ≤ ratio^j := by positivity
    have hyBall : y ∈ closedBall o (2*r) := mem_closedBall.mpr (hyDist.trans (by
      have h := mul_le_mul_of_nonneg_left (show 1-ratio^j ≤ 1 by linarith) hM
      linarith only [hMr,h]))
    exact (not_le_of_gt (hj.trans hyLarge)) (hz hyBall)
  · rw [planarFluxPotential_eq_zero_of_notMem hD hXD]
    exact mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) hcork.le

/-- Geometric information about the chosen physical interior corkscrew. -/
def InteriorPointAtScale (D : Set (Ambient 3)) (z : Ambient 3) (s : ℝ)
    (p : Ambient 3) : Prop :=
  p ∈ D ∧ dist p z ≤ s/4 ∧ s/8 ≤ infDist p Dᶜ

/-- Turn the actual interior corkscrew ball and its known displacement
into the clearance formulation used by the comparisons. -/
theorem interiorPointAtScale_of_ball {D : Set (Ambient 3)} (hDc : Dᶜ.Nonempty)
    {z x : Ambient 3} {r : ℝ} (hr : 0 < r) (hDist : dist x z ≤ r/4)
    (hBall : ball x (r/8) ⊆ D) : InteriorPointAtScale D z r x := by
  refine ⟨hBall (mem_ball_self (by positivity)),hDist,?_⟩
  rw [le_infDist hDc]
  intro y hy
  by_contra! h
  exact hy (hBall (mem_ball.mpr (dist_comm x y ▸ h)))

/-- A single-scale comparison in the physical solution, for two points
at clearance at least one eighth of the radius. -/
def ComparableScaleBound (D : Set (Ambient 3)) : Prop :=
  ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s →
    ∀ x ∈ D ∩ closedBall z (4*s), ∀ y ∈ D ∩ closedBall z (4*s),
      s/8 ≤ infDist x Dᶜ → s/8 ≤ infDist y Dᶜ →
      planarFluxPotential D x ≤ (2:ℝ)^128*planarFluxPotential D y

private theorem pointAtScale_mem_test {D : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (hs : 0 < s) {x : Ambient 3} (hx : InteriorPointAtScale D z s x) :
    x ∈ D ∩ closedBall z (4*s) :=
  ⟨hx.1, mem_closedBall.mpr (hx.2.1.trans (by linarith))⟩

/-- Dyadically transporting an actual corkscrew value. Both consecutive
points meet the very same test at the smaller of their two scales. -/
theorem corkscrew_dyadic_compare {D : Set (Ambient 3)}
    (hScale : ComparableScaleBound D)
    (choose : Ambient 3 → ℝ → Ambient 3)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (z : Ambient 3) (hz : z ∈ frontier D) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    planarFluxPotential D (choose z s) ≤ ((2:ℝ)^128)^j *
      planarFluxPotential D (choose z (s*2^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r := s*(2:ℝ)^j
    have hr : 0 < r := by dsimp [r]; positivity
    have hp := hChoose z hz r hr
    have hq := hChoose z hz (2*r) (by positivity)
    have hSmall : r/8 ≤ infDist (choose z (2*r)) Dᶜ := by linarith only [hq.2.2,hr]
    have hC : choose z (2*r) ∈ D ∩ closedBall z (4*r) :=
      ⟨hq.1, mem_closedBall.mpr (hq.2.1.trans (by linarith))⟩
    have h := hScale z hz r hr _ (pointAtScale_mem_test hr hp) _ hC hp.2.2 hSmall
    have hI : s*(2:ℝ)^(j+1) = 2*r := by dsimp [r]; rw [pow_succ]; ring
    rw [hI]
    calc
      _ ≤ ((2:ℝ)^128)^j * planarFluxPotential D (choose z r) := ih
      _ ≤ ((2:ℝ)^128)^j * ((2:ℝ)^128*planarFluxPotential D (choose z (2*r))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        rw [show ((2:ℝ)^128)^(j+1) = ((2:ℝ)^128)^j*(2:ℝ)^128 from pow_succ _ _,
          mul_assoc]

/-- The polynomial Harnack estimate needed for Carleson follows from
one-scale comparisons, even when the nearest true boundary point differs
from the test center. -/
theorem planar_profile_harnack_envelope {D : Set (Ambient 3)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x) (hScale : ComparableScaleBound D)
    (choose : Ambient 3 → ℝ → Ambient 3)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Ambient 3) (ho : o ∈ frontier D) {r : ℝ} (hr : 0 < r)
    {x : Ambient 3} (hx : x ∈ D ∩ closedBall o (2*r)) :
    planarFluxPotential D x ≤ (2:ℝ)^1664 * max 1 ((r/infDist x Dᶜ)^128) *
      planarFluxPotential D (choose o r) := by
  classical
  let u := planarFluxPotential D
  let d := infDist x Dᶜ
  have hd : 0 < d :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mp (notMem_compl_iff.mpr hx.1)
  have hc := hChoose o ho r hr
  have hcPos : 0 ≤ u (choose o r) := planarFluxPotential_nonneg hD hUp hBelow _
  by_cases hLarge : r/8 ≤ d
  · have hxB : x ∈ D ∩ closedBall o (4*r) :=
      ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩
    have h := hScale o ho r hr x hxB _ (pointAtScale_mem_test hr hc) hLarge hc.2.2
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 128 ≤ 1664))
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _))) hcPos)
  · have hSmall : d < r/8 := lt_of_not_ge hLarge
    have hProper : D ≠ univ := fun h => hDc.elim fun p hp => hp (h ▸ mem_univ p)
    obtain ⟨z,hz,hzd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx.1 hProper
    change d = dist x z at hzd
    let s := 8*d
    have hs : 0 < s := by dsimp [s]; positivity
    have hsr : s < r := by dsimp [s]; linarith
    have hex : ∃ j : ℕ, r ≤ s*(2:ℝ)^j := by
      have hT := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hs
      exact (hT.eventually (eventually_ge_atTop r)).exists
    let j := Nat.find hex
    have hj : r ≤ s*(2:ℝ)^j := Nat.find_spec hex
    have hjPos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      rw [hj0,pow_zero,mul_one] at hj
      exact (not_le_of_gt hsr) hj
    have hjPrev : s*(2:ℝ)^(j-1) < r :=
      lt_of_not_ge (Nat.find_min hex (by omega : j-1 < Nat.find hex))
    let R := s*(2:ℝ)^j
    have hR : 0 < R := by dsimp [R]; positivity
    have hRup : R < 2*r := by
      dsimp [R]
      rw [show j = (j-1)+1 by omega,pow_succ]
      linarith only [hjPrev]
    have hzO : dist z o ≤ d+2*r := by
      have h := dist_triangle z x o
      rw [dist_comm z x, ← hzd] at h
      exact h.trans (add_le_add_right (mem_closedBall.mp hx.2) _)
    have hCorkO := hChoose z hz R hR
    have hcB : choose z R ∈ D ∩ closedBall o (4*r) := by
      refine ⟨hCorkO.1,mem_closedBall.mpr ?_⟩
      exact (dist_triangle _ z o).trans (by linarith only [hCorkO.2.1,hzO,hRup,hSmall,hr])
    have hxB : x ∈ D ∩ closedBall z (4*s) := by
      refine ⟨hx.1,mem_closedBall.mpr ?_⟩
      rw [← hzd]
      dsimp [s]
      linarith only [hd]
    have hFirst := hScale z hz s hs x hxB _ (pointAtScale_mem_test hs (hChoose z hz s hs))
      (by dsimp [s,d]; ring_nf; exact le_rfl) (hChoose z hz s hs).2.2
    have hMiddle := corkscrew_dyadic_compare hScale choose hChoose z hz hs j
    have hLast := hScale o ho r hr _ hcB _ (pointAtScale_mem_test hr hc)
      (by linarith only [hj,hCorkO.2.2]) hc.2.2
    have hPow : (2:ℝ)^j ≤ r/d := by
      apply (le_div_iff₀ hd).2
      dsimp [R,s] at hRup
      nlinarith only [hRup,hr]
    have hProd : ((2:ℝ)^128)^j ≤ max 1 ((r/d)^128) := by
      rw [← pow_mul,Nat.mul_comm 128, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hPow _).trans (le_max_right _ _)
    calc
      _ ≤ (2:ℝ)^128*u (choose z s) := hFirst
      _ ≤ (2:ℝ)^128*(((2:ℝ)^128)^j*u (choose z R)) :=
        mul_le_mul_of_nonneg_left hMiddle (by positivity)
      _ ≤ (2:ℝ)^128*(((2:ℝ)^128)^j*((2:ℝ)^128*u (choose o r))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLast (by positivity)) (by positivity)
      _ = (2:ℝ)^256*(((2:ℝ)^128)^j)*u (choose o r) := by
        rw [show (2:ℝ)^256 = (2:ℝ)^128*(2:ℝ)^128 by rw [← pow_add]]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by decide : 256 ≤ 1664)) hProd
        (by positivity) (by positivity)) hcPos

/-- Carleson comparison for the outward profile with its physical
corkscrew choice and one-scale Harnack comparison. -/
theorem physical_carleson_of_comparable_scale {D : Set (Ambient 3)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Ambient 3 → ℝ → Ambient 3)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Ambient 3) (ho : o ∈ frontier D) {r : ℝ} (hr : 0 < r)
    (hPositive : 0 < planarFluxPotential D (choose o r)) :
    ∀ x ∈ closedBall o r, planarFluxPotential D x ≤ (2:ℝ)^3840 * planarFluxPotential D (choose o r) :=
  planar_profile_carleson3840 hD hDc hUp hBelow hCont hCone o (choose o r) hr hPositive
    (fun _ hx => planar_profile_harnack_envelope hD hDc hUp hBelow hScale choose hChoose o ho hr hx)

theorem corkscrew_dyadic_compare_reverse {D : Set (Ambient 3)}
    (hScale : ComparableScaleBound D)
    (choose : Ambient 3 → ℝ → Ambient 3)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (z : Ambient 3) (hz : z ∈ frontier D) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    planarFluxPotential D (choose z (s*2^j)) ≤ ((2:ℝ)^128)^j *
      planarFluxPotential D (choose z s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r := s*(2:ℝ)^j
    have hr : 0 < r := by dsimp [r]; positivity
    have hp := hChoose z hz r hr
    have hq := hChoose z hz (2*r) (by positivity)
    have hSmall : r/8 ≤ infDist (choose z (2*r)) Dᶜ := by linarith only [hq.2.2,hr]
    have hC : choose z (2*r) ∈ D ∩ closedBall z (4*r) :=
      ⟨hq.1, mem_closedBall.mpr (hq.2.1.trans (by linarith))⟩
    have h := hScale z hz r hr _ hC _ (pointAtScale_mem_test hr hp) hSmall hp.2.2
    have hI : s*(2:ℝ)^(j+1) = 2*r := by dsimp [r]; rw [pow_succ]; ring
    rw [hI]
    calc
      _ ≤ (2:ℝ)^128*planarFluxPotential D (choose z r) := h
      _ ≤ (2:ℝ)^128*(((2:ℝ)^128)^j*planarFluxPotential D (choose z s)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [show ((2:ℝ)^128)^(j+1) = (2:ℝ)^128*(((2:ℝ)^128)^j) from pow_succ' _ _,
          mul_assoc]

/-- At the concrete aperture scale (t/40) the enclosing profile
comparison costs at most the manuscript factor (2^{3840+14\cdot128}).
There are ten dyadic scale changes and one comparable-scale comparison. -/
theorem physical_long_carleson_aperture {D : Set (Ambient 3)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hBelow : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Ambient 3 → ℝ → Ambient 3)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (a z : Ambient 3) (hz : z ∈ frontier D) {t : ℝ} (ht : 0 < t)
    (hCenter : dist a z ≤ 4*t)
    (hPositive : 0 < planarFluxPotential D (choose z (16*t))) :
    ∀ x ∈ closedBall a (12*t),
      planarFluxPotential D x ≤ (2:ℝ)^(3840+14*128)*planarFluxPotential D (choose z (t/40)) := by
  let u := planarFluxPotential D
  intro x hx
  have hx' : x ∈ closedBall z (16*t) := by
    apply mem_closedBall.mpr
    exact (dist_triangle x a z).trans (by linarith only [mem_closedBall.mp hx,hCenter])
  have hCar := physical_carleson_of_comparable_scale hD hDc hUp hBelow hCont hCone hScale
    choose hChoose z hz (show 0 < 16*t by positivity) hPositive x hx'
  let r := (t/40)*(2:ℝ)^10
  have hr : 0 < r := by dsimp [r]; positivity
  have hEval : r = (128/5)*t := by dsimp [r]; ring
  have h₁ := hChoose z hz (16*t) (by positivity)
  have h₂ := hChoose z hz r hr
  have hOther : choose z r ∈ D ∩ closedBall z (4*(16*t)) :=
    ⟨h₂.1,mem_closedBall.mpr (h₂.2.1.trans (by rw [hEval]; linarith))⟩
  have hClear : (16*t)/8 ≤ infDist (choose z r) Dᶜ := by
    exact (show (16*t)/8 ≤ r/8 by rw [hEval]; linarith).trans h₂.2.2
  have hStep := hScale z hz (16*t) (by positivity) _
    (pointAtScale_mem_test (by positivity) h₁) _ hOther h₁.2.2 hClear
  have hChain := corkscrew_dyadic_compare_reverse hScale choose hChoose z hz
    (show 0 < t/40 by positivity) 10
  have hPos := planarFluxPotential_nonneg hD hUp hBelow (choose z (t/40))
  calc
    _ ≤ (2:ℝ)^3840*u (choose z (16*t)) := hCar
    _ ≤ (2:ℝ)^3840*((2:ℝ)^128*u (choose z r)) := mul_le_mul_of_nonneg_left hStep (by positivity)
    _ ≤ (2:ℝ)^3840*((2:ℝ)^128*(((2:ℝ)^128)^10*u (choose z (t/40)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hChain (by positivity)) (by positivity)
    _ = (2:ℝ)^(3840+11*128)*u (choose z (t/40)) := by
      rw [← pow_mul, ← mul_assoc ((2:ℝ)^128), ← mul_assoc, ← pow_add, ← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) hPos

end ABG4.PhysicalCarleson
