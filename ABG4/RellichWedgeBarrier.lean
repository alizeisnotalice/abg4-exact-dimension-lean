module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace ABG4.Rellich

open InnerProductSpace
open scoped Laplacian Topology

/-- Uniform angular factor for the exponent (3/5) on a sector of opening (3π/2). -/
noncomputable def wedgeAngularMin : ℝ := Real.cos (9 * Real.pi / 20)

/-- Principal complex power barrier on the transverse plane. -/
noncomputable def wedgeBarrier (z : ℂ) : ℝ := (z ^ ((3 / 5 : ℝ) : ℂ)).re

theorem wedgeAngularMin_pos : 0 < wedgeAngularMin := by
  unfold wedgeAngularMin
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem wedgeBarrier_polar (z : ℂ) :
    wedgeBarrier z = ‖z‖ ^ (3 / 5 : ℝ) * Real.cos (z.arg * (3 / 5)) :=
  Complex.cpow_ofReal_re z _

theorem wedgeBarrier_bounds {z : ℂ} (hz : |z.arg| ≤ 3 * Real.pi / 4) :
    wedgeAngularMin * ‖z‖ ^ (3 / 5 : ℝ) ≤ wedgeBarrier z ∧
      wedgeBarrier z ≤ ‖z‖ ^ (3 / 5 : ℝ) := by
  rw [wedgeBarrier_polar]
  have harg : |z.arg * (3 / 5 : ℝ)| ≤ 9 * Real.pi / 20 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    linarith
  have hcos : wedgeAngularMin ≤ Real.cos (z.arg * (3 / 5)) := by
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  have hr : 0 ≤ ‖z‖ ^ (3 / 5 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  exact ⟨ by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcos hr,
    (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hr).trans_eq (mul_one _)⟩

theorem wedgeBarrier_zero : wedgeBarrier 0 = 0 := by
  rw [wedgeBarrier_polar, norm_zero, Real.zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0), zero_mul]

theorem wedge_mem_slitPlane {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| ≤ 3 * Real.pi / 4) :
    z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hz⟩
  intro he
  rw [he, abs_of_pos Real.pi_pos] at ha
  linarith [Real.pi_pos]

theorem wedgeBarrier_harmonicAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HarmonicAt wedgeBarrier z := by
  exact ((analyticAt_id.cpow analyticAt_const) hz).harmonicAt_re

theorem wedgeBarrier_continuousAt {z : ℂ} (hz : |z.arg| ≤ 3 * Real.pi / 4) :
    ContinuousAt wedgeBarrier z := by
  rcases eq_or_ne z 0 with rfl | hne
  · exact Complex.continuous_re.continuousAt.comp
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simp))
  · exact (wedgeBarrier_harmonicAt (wedge_mem_slitPlane hne hz)).1.continuousAt

/-- Barrier on a unit wedge cylinder, with axial midpoint (s₀). -/
noncomputable def wedgeCylinderValue (s₀ : ℝ) (z : ℂ) (s : ℝ) : ℝ :=
  (2 / wedgeAngularMin) * wedgeBarrier z + ((s - s₀) ^ 2 - ‖z‖ ^ 2 / 2)

private theorem wedgeCylinderValue_lower {s₀ s : ℝ} {z : ℂ}
    (harg : |z.arg| ≤ 3 * Real.pi / 4) (hr : ‖z‖ ≤ 1) :
    (3 / 2) * ‖z‖ ^ (3 / 5 : ℝ) + (s - s₀) ^ 2 ≤ wedgeCylinderValue s₀ z s := by
  have hterm : 2 * ‖z‖ ^ (3 / 5 : ℝ) ≤ (2 / wedgeAngularMin) * wedgeBarrier z := by
    calc
      _ = (2 / wedgeAngularMin) * (wedgeAngularMin * ‖z‖ ^ (3 / 5 : ℝ)) := by
        field_simp [wedgeAngularMin_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (wedgeBarrier_bounds harg).1
        (div_nonneg (by norm_num) wedgeAngularMin_pos.le)
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr (by norm_num) (by norm_num)
  unfold wedgeCylinderValue
  linarith

/-- On the unit cylinder this barrier is nonnegative on each graph face and the entire edge. -/
theorem wedgeCylinderValue_nonneg {s₀ s : ℝ} {z : ℂ}
    (harg : |z.arg| ≤ 3 * Real.pi / 4) (hr : ‖z‖ ≤ 1) :
    0 ≤ wedgeCylinderValue s₀ z s := by
  have h := wedgeCylinderValue_lower (s₀ := s₀) (s := s) harg hr
  exact (by positivity : 0 ≤ (3 / 2) * ‖z‖ ^ (3 / 5 : ℝ) + (s - s₀) ^ 2).trans h

/-- The barrier is at least one on both axial caps. -/
theorem one_le_wedgeCylinderValue_on_cap {s₀ s : ℝ} {z : ℂ}
    (harg : |z.arg| ≤ 3 * Real.pi / 4) (hr : ‖z‖ ≤ 1) (hs : |s - s₀| = 1) :
    1 ≤ wedgeCylinderValue s₀ z s := by
  have h := wedgeCylinderValue_lower (s₀ := s₀) (s := s) harg hr
  have hs' : (s - s₀) ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hp : 0 ≤ ‖z‖ ^ (3 / 5 : ℝ) := by positivity
  linarith

/-- The barrier is at least one on the unit outer cylinder. -/
theorem one_le_wedgeCylinderValue_on_outer {s₀ s : ℝ} {z : ℂ}
    (harg : |z.arg| ≤ 3 * Real.pi / 4) (hr : ‖z‖ = 1) :
    1 ≤ wedgeCylinderValue s₀ z s := by
  have h := wedgeCylinderValue_lower (s₀ := s₀) (s := s) harg hr.le
  rw [hr, Real.one_rpow] at h
  nlinarith [sq_nonneg (s - s₀)]

/-- The barrier gives an order (3/5) bound in its middle transverse plane. -/
theorem wedgeCylinderValue_at_center_le {s₀ : ℝ} {z : ℂ}
    (harg : |z.arg| ≤ 3 * Real.pi / 4) :
    wedgeCylinderValue s₀ z s₀ ≤ (2 / wedgeAngularMin) * ‖z‖ ^ (3 / 5 : ℝ) := by
  unfold wedgeCylinderValue
  have h := mul_le_mul_of_nonneg_left (wedgeBarrier_bounds harg).2
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) wedgeAngularMin_pos.le)
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  linarith [sq_nonneg ‖z‖]


/-- Euclidean space in transverse complex and longitudinal real coordinates. -/
abbrev WedgePoint := WithLp 2 (ℂ × ℝ)

private noncomputable def wedgeFst : WedgePoint →L[ℝ] ℂ := WithLp.fstL 2 ℝ ℂ ℝ

private noncomputable def wedgeSnd : WedgePoint →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℂ ℝ

private theorem iteratedFDeriv_comp_right_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} {D : Set F} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) {x : E} (hx : L x ∈ D) :
    iteratedFDeriv ℝ 2 (f ∘ L) x =
      (iteratedFDeriv ℝ 2 f (L x)).compContinuousLinearMap fun _ ↦ L := by
  have hpre : IsOpen (L ⁻¹' D) := hD.preimage L.continuous
  have hh := L.iteratedFDerivWithin_comp_right hf hD.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) (by norm_num)
  rwa [iteratedFDerivWithin_of_isOpen 2 hpre (show x ∈ L ⁻¹' D from hx),
    iteratedFDerivWithin_of_isOpen 2 hD hx] at hh

private theorem map_diagonal {A B : Type*} (f : A → B) (a : A) :
    (fun i : Fin 2 ↦ f (![a, a] i)) = ![f a, f a] := by
  funext i
  fin_cases i <;> rfl

private theorem diagonal_zero {E : Type*} [Zero E] : (![0, 0] : Fin 2 → E) = 0 := by
  funext i
  fin_cases i <;> rfl

private theorem laplacian_wedgeFst {f : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) {x : WedgePoint} (hx : wedgeFst x ∈ D) :
    Δ (f ∘ wedgeFst) x = Δ f (wedgeFst x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (Complex.orthonormalBasisOneI.prod (OrthonormalBasis.singleton (Fin 1) ℝ)),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ Complex.orthonormalBasisOneI]
  dsimp only
  rw [iteratedFDeriv_comp_right_open wedgeFst hD hf hx, Fintype.sum_sum_type]
  simp [wedgeFst, map_diagonal, diagonal_zero]

private theorem laplacian_wedgeSnd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : WedgePoint) :
    Δ (f ∘ wedgeSnd) x = Δ f (wedgeSnd x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (Complex.orthonormalBasisOneI.prod (OrthonormalBasis.singleton (Fin 1) ℝ)),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (OrthonormalBasis.singleton (Fin 1) ℝ)]
  dsimp only
  rw [wedgeSnd.iteratedFDeriv_comp_right hf x (i := 2) (by norm_num), Fintype.sum_sum_type]
  simp [wedgeSnd, map_diagonal, diagonal_zero]

/-- The planar barrier remains harmonic after adding a longitudinal coordinate. -/
theorem harmonicAt_wedgeBarrier_fst {x : WedgePoint} (hx : x.fst ∈ Complex.slitPlane) :
    HarmonicAt (fun y : WedgePoint ↦ wedgeBarrier y.fst) x := by
  change HarmonicAt (wedgeBarrier ∘ wedgeFst) x
  have hw : HarmonicOnNhd wedgeBarrier Complex.slitPlane := fun _ ↦ wedgeBarrier_harmonicAt
  refine ⟨(hw _ hx).1.comp_continuousLinearMap wedgeFst, ?_⟩
  have hopen : IsOpen (wedgeFst ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage wedgeFst.continuous
  filter_upwards [hopen.mem_nhds (show x ∈ wedgeFst ⁻¹' Complex.slitPlane from hx)] with y hy
  rw [laplacian_wedgeFst Complex.isOpen_slitPlane hw.contDiffOn hy]
  exact Filter.EventuallyEq.eq_of_nhds (hw _ hy).2

private theorem laplacian_shiftSq (s₀ s : ℝ) :
    Δ (fun t : ℝ ↦ (t - s₀) ^ 2) s = 2 := by
  rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_comp_sub_const (f := fun t : ℝ ↦ t ^ 2)]
  norm_num

private theorem contDiff_transverseSq : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← Complex.reCLM_apply,
    ← Complex.imCLM_apply]
  fun_prop

private theorem laplacian_transverseSq (z : ℂ) :
    Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
  have he : (fun w : ℂ ↦ ‖w‖ ^ 2) =
      ((fun t : ℝ ↦ t ^ 2) ∘ Complex.reCLM) + ((fun t : ℝ ↦ t ^ 2) ∘ Complex.imCLM) := by
    ext w
    change ‖w‖ ^ 2 = ((fun t : ℝ ↦ t ^ 2) ∘ Complex.reCLM) w +
      ((fun t : ℝ ↦ t ^ 2) ∘ Complex.imCLM) w
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, pow_two]
  rw [he]
  have hsq : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2) := by fun_prop
  rw [ContDiffAt.laplacian_add (hsq.comp_continuousLinearMap (g := Complex.reCLM)).contDiffAt
      (hsq.comp_continuousLinearMap (g := Complex.imCLM)).contDiffAt]
  simp [laplacian_eq_iteratedFDeriv_complexPlane,
    Complex.reCLM.iteratedFDeriv_comp_right hsq _ (i := 2) (by norm_num),
    Complex.imCLM.iteratedFDeriv_comp_right hsq _ (i := 2) (by norm_num),
    map_diagonal, diagonal_zero]
  have hdiag : (![1, 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hdiag, ← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv]
  norm_num

/-- The longitudinal square minus half the transverse squared radius has zero Laplacian. -/
theorem harmonicAt_wedgeCylinderCorrection (s₀ : ℝ) (x : WedgePoint) :
    HarmonicAt (fun y : WedgePoint ↦ (y.snd - s₀)^2 - ‖y.fst‖^2 / 2) x := by
  let axial : WedgePoint → ℝ := (fun t : ℝ ↦ (t - s₀) ^ 2) ∘ wedgeSnd
  let transverse : WedgePoint → ℝ := (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ wedgeFst
  have ha : ContDiff ℝ 2 (fun t : ℝ ↦ (t - s₀) ^ 2) := by fun_prop
  have hax : ContDiff ℝ 2 axial := ha.comp_continuousLinearMap
  have htr : ContDiff ℝ 2 transverse := contDiff_transverseSq.comp_continuousLinearMap
  have he : (fun y : WedgePoint ↦ (y.snd - s₀)^2 - ‖y.fst‖^2 / 2) =
      axial - (1 / 2 : ℝ) • transverse := by
    ext y
    change _ = (y.snd - s₀)^2 - (1 / 2 : ℝ) * ‖y.fst‖^2
    ring
  rw [he]
  have hsm : ContDiff ℝ 2 ((1 / 2 : ℝ) • transverse) := by
    change ContDiff ℝ 2 (fun y ↦ (1 / 2 : ℝ) • transverse y)
    exact htr.const_smul (1 / 2 : ℝ)
  have hdiff : ContDiff ℝ 2 (axial - (1 / 2 : ℝ) • transverse) := by
    change ContDiff ℝ 2 (fun y ↦ axial y - ((1 / 2 : ℝ) • transverse) y)
    exact hax.sub hsm
  refine ⟨hdiff.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [hax.contDiffAt.laplacian_sub hsm.contDiffAt, laplacian_smul (1 / 2 : ℝ) htr.contDiffAt]
  change Δ ((fun t : ℝ ↦ (t - s₀) ^ 2) ∘ wedgeSnd) y -
      (1 / 2 : ℝ) * Δ ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ wedgeFst) y = 0
  rw [laplacian_wedgeSnd ha y,
    laplacian_wedgeFst isOpen_univ contDiff_transverseSq.contDiffOn (Set.mem_univ _),
    laplacian_shiftSq, laplacian_transverseSq]
  norm_num

theorem wedgeCylinderValue_harmonicAt {s₀ : ℝ} {x : WedgePoint}
    (hx : x.fst ∈ Complex.slitPlane) :
    HarmonicAt (fun y : WedgePoint ↦ wedgeCylinderValue s₀ y.fst y.snd) x := by
  exact ((harmonicAt_wedgeBarrier_fst hx).const_smul (c := 2 / wedgeAngularMin)).add
    (harmonicAt_wedgeCylinderCorrection s₀ x)


private theorem iteratedDeriv_two_nonpos_of_localMax {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) : iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra! hp
  have hc : ContinuousAt (iteratedDeriv 2 f) 0 := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (hf.continuousAt_iteratedFDeriv (k := 2) (by norm_num))
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < iteratedDeriv 2 f t ∧ f t ≤ f 0 ∧
      ContDiffAt ℝ 2 f t := by
    filter_upwards [continuousAt_const.eventually_lt hc hp, hmax, hf.eventually (by simp)]
      with t hp hm hdiff
    exact ⟨hp, hm, hdiff⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hsc : StrictConvexOn ℝ (Metric.ball (0 : ℝ) r) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_ball _ _)
    · exact fun t ht ↦ ((hball ht).2.2.continuousAt).continuousWithinAt
    · intro t ht
      simpa only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Function.iterate_succ_apply', Function.iterate_one, Function.iterate_zero, iteratedDeriv_zero, id_eq]
        using (hball ht).1
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htr : t < r := half_lt_self hr
  have hleft : -t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Real.dist_eq, abs_of_pos ht] using htr
  have hright : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Real.dist_eq, abs_of_pos ht] using htr
  have h := hsc.2 hleft hright (by linarith : -t ≠ t)
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show ((1 / 2 : ℝ) • (-t) + (1 / 2 : ℝ) • t) = 0 by simp [smul_eq_mul]] at h
  simp only [smul_eq_mul] at h
  linarith [(hball hleft).2.1, (hball hright).2.1]

/-- A twice continuously differentiable real function has nonpositive Laplacian at a local maximum. -/
theorem laplacian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  let v := (stdOrthonormalBasis ℝ E) i
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : E → ℝ := fun y ↦ f (x + y)
  have hg : ContDiffAt ℝ 2 g 0 := by
    exact (by simpa : ContDiffAt ℝ 2 f (x + 0)).comp _
      (by fun_prop : ContDiffAt ℝ 2 (fun y : E ↦ x + y) 0)
  obtain ⟨D, hD, hD0, hgD⟩ := hg.contDiffOn' le_rfl (by simp)
  have hline := iteratedFDeriv_comp_right_open L hD (f := g) (by simpa using hgD)
    (show L 0 ∈ D by simpa using hD0)
  have hsecond : iteratedDeriv 2 (g ∘ L) 0 = iteratedFDeriv ℝ 2 f x ![v, v] := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hline, L.map_zero]
    have hshift : iteratedFDeriv ℝ 2 g 0 = iteratedFDeriv ℝ 2 f x := by
      simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := f) 2 x 0
    rw [hshift]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply congrArg (iteratedFDeriv ℝ 2 f x)
    funext j
    fin_cases j <;> simp [L]
  rw [← hsecond]
  apply iteratedDeriv_two_nonpos_of_localMax
  · exact (show ContDiffAt ℝ 2 g (L 0) by simpa using hg).comp_continuousLinearMap L
  · have he : x + L 0 = x := by simp
    rw [← he] at hmax
    exact hmax.comp_continuous (g := fun t ↦ x + L t) (by fun_prop)

private theorem contDiff_wedgeRadiusSq :
    ContDiff ℝ 2 (fun x : WedgePoint ↦ ‖x.fst‖ ^ 2) := by
  exact contDiff_transverseSq.comp_continuousLinearMap (g := wedgeFst)

private theorem laplacian_wedgeRadiusSq (x : WedgePoint) :
    Δ (fun y : WedgePoint ↦ ‖y.fst‖ ^ 2) x = 4 := by
  change Δ ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ wedgeFst) x = 4
  rw [laplacian_wedgeFst isOpen_univ contDiff_transverseSq.contDiffOn (Set.mem_univ _),
    laplacian_transverseSq]

/-- Weak maximum principle on a compact subset of the unit transverse cylinder. -/
theorem wedgeCylinder_maximum {K D : Set WedgePoint} {f : WedgePoint → ℝ}
    (hK : IsCompact K) (hKD : D ⊆ K) (hD : IsOpen D) (hc : ContinuousOn f K)
    (hr : ∀ x ∈ K, ‖x.fst‖ ≤ 1)
    (hsub : ∀ x ∈ D, ContDiffAt ℝ 2 f x ∧ 0 ≤ Δ f x)
    (hb : ∀ x ∈ K \ D, f x ≤ 0) :
    ∀ x ∈ K, f x ≤ 0 := by
  intro x hx
  by_contra! hp
  let ε := f x / 2
  have hε : 0 < ε := half_pos hp
  let q : WedgePoint → ℝ := fun y ↦ ‖y.fst‖ ^ 2
  let g : WedgePoint → ℝ := f + ε • q
  have hq : ContDiff ℝ 2 (ε • q) := by
    change ContDiff ℝ 2 (fun y ↦ ε • q y)
    exact contDiff_wedgeRadiusSq.const_smul ε
  have hcg : ContinuousOn g K := by
    change ContinuousOn (fun y ↦ f y + (ε • q) y) K
    exact hc.add hq.continuous.continuousOn
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hcg
  have hgy : ε < g y := by
    have hxy : g x ≤ g y := hm hx
    change f x + ε * ‖x.fst‖ ^ 2 ≤ g y at hxy
    have hz := mul_nonneg hε.le (sq_nonneg ‖x.fst‖)
    dsimp [ε] at *
    nlinarith
  have hyD : y ∈ D := by
    by_contra hyD
    have hb0 := hb y ⟨hy, hyD⟩
    have hq1 : ‖y.fst‖ ^ 2 ≤ 1 := by
      nlinarith [hr y hy, norm_nonneg y.fst]
    change ε < f y + ε * ‖y.fst‖ ^ 2 at hgy
    linarith [mul_le_mul_of_nonneg_left hq1 hε.le]
  have ⟨hdf, hΔf⟩ := hsub y hyD
  have hgd : ContDiffAt ℝ 2 g y := by
    change ContDiffAt ℝ 2 (fun z ↦ f z + (ε • q) z) y
    exact hdf.add hq.contDiffAt
  have hmax := hm.isLocalMax (Filter.mem_of_superset (hD.mem_nhds hyD) hKD)
  have hΔg := laplacian_nonpos_of_localMax hgd hmax
  have hΔpos : Δ g y = Δ f y + ε * 4 := by
    dsimp only [g]
    rw [hdf.laplacian_add hq.contDiffAt,
      laplacian_smul ε contDiff_wedgeRadiusSq.contDiffAt, laplacian_wedgeRadiusSq]
    rfl
  linarith

/-- The corrected barrier dominates a harmonic function with zero lateral data and
upper bound `M` on the artificial caps, on a compact subset of the wedge cylinder. -/
theorem le_wedgeCylinderValue {K D : Set WedgePoint} {u : WedgePoint → ℝ}
    {s₀ M : ℝ}
    (hK : IsCompact K) (hKD : D ⊆ K) (hD : IsOpen D) (hcu : ContinuousOn u K)
    (hr : ∀ x ∈ K, ‖x.fst‖ ≤ 1)
    (ha : ∀ x ∈ K, |x.fst.arg| ≤ 3 * Real.pi / 4)
    (havoid : ∀ x ∈ D, x.fst ≠ 0)
    (hu : HarmonicOnNhd u D) (hM : 0 ≤ M) (hbound : ∀ x ∈ K, u x ≤ M)
    (hface : ∀ x ∈ K \ D, u x ≤ 0 ∨ ‖x.fst‖ = 1 ∨ |x.snd - s₀| = 1) :
    ∀ x ∈ K, u x ≤ M * wedgeCylinderValue s₀ x.fst x.snd := by
  let V : WedgePoint → ℝ := fun x ↦ wedgeCylinderValue s₀ x.fst x.snd
  have hV : ContinuousOn V K := by
    have hfst : Continuous (fun x : WedgePoint ↦ x.fst) := wedgeFst.continuous
    have hsnd : Continuous (fun x : WedgePoint ↦ x.snd) := wedgeSnd.continuous
    have hw : ContinuousOn (fun x : WedgePoint ↦ wedgeBarrier x.fst) K :=
      fun x hx ↦ ((wedgeBarrier_continuousAt (ha x hx)).comp hfst.continuousAt).continuousWithinAt
    unfold V wedgeCylinderValue
    fun_prop
  let f := u - M • V
  have hf : ContinuousOn f K := by
    change ContinuousOn (fun y ↦ u y - (M • V) y) K
    exact hcu.sub (hV.const_smul M)
  have hfd : HarmonicOnNhd f D := by
    intro x hx
    exact (hu x hx).sub ((wedgeCylinderValue_harmonicAt
      (s₀ := s₀) (wedge_mem_slitPlane (havoid x hx) (ha x (hKD hx)))).const_smul (c := M))
  have hfb : ∀ x ∈ K \ D, f x ≤ 0 := by
    rintro x hx
    change u x - M * wedgeCylinderValue s₀ x.fst x.snd ≤ 0
    rcases hface x hx with hu0 | hr1 | hs1
    · exact sub_nonpos.mpr (hu0.trans (mul_nonneg hM (wedgeCylinderValue_nonneg
        (ha x hx.1) (hr x hx.1))))
    · exact sub_nonpos.mpr ((hbound x hx.1).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (one_le_wedgeCylinderValue_on_outer (s₀ := s₀) (s := x.snd) (ha x hx.1) hr1) hM))
    · exact sub_nonpos.mpr ((hbound x hx.1).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (one_le_wedgeCylinderValue_on_cap (ha x hx.1) (hr x hx.1) hs1) hM))
  intro x hx
  apply sub_nonpos.mp
  exact wedgeCylinder_maximum hK hKD hD hf hr (fun y hy ↦
    ⟨(hfd y hy).1, le_of_eq (Filter.EventuallyEq.eq_of_nhds (hfd y hy).2).symm⟩) hfb x hx

/-- Closed unit-radius and unit-half-length wedge cylinder of half-angle `θ`. -/
def wedgeCylinderClosed (θ s₀ : ℝ) : Set WedgePoint :=
  {x | ‖x.fst‖ ≤ 1 ∧ |x.snd - s₀| ≤ 1 ∧ ‖x.fst‖ * Real.cos θ ≤ x.fst.re}

/-- Open wedge cylinder given by strict radial, axial, and angular inequalities. -/
def wedgeCylinderOpen (θ s₀ : ℝ) : Set WedgePoint :=
  {x | ‖x.fst‖ < 1 ∧ |x.snd - s₀| < 1 ∧ ‖x.fst‖ * Real.cos θ < x.fst.re}

theorem wedgeCylinderOpen_subset_closed (θ s₀ : ℝ) :
    wedgeCylinderOpen θ s₀ ⊆ wedgeCylinderClosed θ s₀ :=
  fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem isOpen_wedgeCylinderOpen (θ s₀ : ℝ) : IsOpen (wedgeCylinderOpen θ s₀) := by
  have hf : Continuous (fun x : WedgePoint ↦ x.fst) := wedgeFst.continuous
  have hs : Continuous (fun x : WedgePoint ↦ x.snd) := wedgeSnd.continuous
  change IsOpen ({x : WedgePoint | ‖x.fst‖ < 1} ∩
    ({x : WedgePoint | |x.snd - s₀| < 1} ∩
      {x : WedgePoint | ‖x.fst‖ * Real.cos θ < x.fst.re}))
  apply IsOpen.inter
  · exact isOpen_lt (by fun_prop) continuous_const
  · apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt (by fun_prop) (Complex.continuous_re.comp hf)

theorem isCompact_wedgeCylinderClosed (θ s₀ : ℝ) :
    IsCompact (wedgeCylinderClosed θ s₀) := by
  have hf : Continuous (fun x : WedgePoint ↦ x.fst) := wedgeFst.continuous
  have hs : Continuous (fun x : WedgePoint ↦ x.snd) := wedgeSnd.continuous
  have hc : IsClosed (wedgeCylinderClosed θ s₀) := by
    change IsClosed ({x : WedgePoint | ‖x.fst‖ ≤ 1} ∩
      ({x : WedgePoint | |x.snd - s₀| ≤ 1} ∩
        {x : WedgePoint | ‖x.fst‖ * Real.cos θ ≤ x.fst.re}))
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · apply IsClosed.inter
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le (by fun_prop) (Complex.continuous_re.comp hf)
  have hprod := (isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1))
  refine (hprod.image (WithLp.prod_continuous_toLp 2 ℂ ℝ)).of_isClosed_subset hc ?_
  intro x hx
  refine ⟨(x.fst, x.snd), ⟨?_, ?_⟩, rfl⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  · have hor := abs_le.mp hx.2.1
    exact ⟨by linarith [hor.1], by linarith [hor.2]⟩

theorem wedgeAngularCondition_iff {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (z : ℂ) :
    ‖z‖ * Real.cos θ ≤ z.re ↔ |z.arg| ≤ θ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hθ₀]
  rw [← Complex.norm_mul_cos_arg, mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hz), ← Real.cos_abs z.arg]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hθ₀, hθπ⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩

/-- A bounded harmonic function that vanishes on the wedge walls has order `3/5`
decay in the middle plane of the unit wedge cylinder. -/
theorem wedgeCylinder_decay_on_midplane {θ s₀ M : ℝ} {u : WedgePoint → ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 3 * Real.pi / 4) (hM : 0 ≤ M)
    (hc : ContinuousOn u (wedgeCylinderClosed θ s₀))
    (hu : HarmonicOnNhd u (wedgeCylinderOpen θ s₀))
    (hbound : ∀ x ∈ wedgeCylinderClosed θ s₀, u x ≤ M)
    (hwall : ∀ x ∈ wedgeCylinderClosed θ s₀, ‖x.fst‖ * Real.cos θ = x.fst.re → u x ≤ 0)
    {x : WedgePoint} (hx : x ∈ wedgeCylinderClosed θ s₀) (hs : x.snd = s₀) :
    u x ≤ M * (2 / wedgeAngularMin) * ‖x.fst‖ ^ (3 / 5 : ℝ) := by
  have hangle : ∀ y ∈ wedgeCylinderClosed θ s₀, |y.fst.arg| ≤ 3 * Real.pi / 4 := by
    intro y hy
    exact ((wedgeAngularCondition_iff hθ₀ (by linarith [Real.pi_pos]) y.fst).mp hy.2.2).trans hθ
  have havoid : ∀ y ∈ wedgeCylinderOpen θ s₀, y.fst ≠ 0 := by
    intro y hy hy0
    simpa [hy0] using hy.2.2
  have hb : ∀ y ∈ wedgeCylinderClosed θ s₀ \ wedgeCylinderOpen θ s₀,
      u y ≤ 0 ∨ ‖y.fst‖ = 1 ∨ |y.snd - s₀| = 1 := by
    rintro y ⟨hy, hn⟩
    rcases lt_or_eq_of_le hy.1 with hr | hr
    · rcases lt_or_eq_of_le hy.2.1 with hs | hs
      · rcases lt_or_eq_of_le hy.2.2 with ha | ha
        · exact (hn ⟨hr, hs, ha⟩).elim
        · exact Or.inl (hwall y hy ha)
      · exact Or.inr (Or.inr hs)
    · exact Or.inr (Or.inl hr)
  have hv := le_wedgeCylinderValue (isCompact_wedgeCylinderClosed θ s₀)
    (wedgeCylinderOpen_subset_closed θ s₀) (isOpen_wedgeCylinderOpen θ s₀) hc
    (fun _ hy ↦ hy.1) hangle havoid hu hM hbound hb x hx
  rw [hs] at hv
  calc
    u x ≤ M * wedgeCylinderValue s₀ x.fst s₀ := hv
    _ ≤ M * ((2 / wedgeAngularMin) * ‖x.fst‖ ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (wedgeCylinderValue_at_center_le (hangle x hx)) hM
    _ = _ := (mul_assoc _ _ _).symm


section PhysicalChart

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem affineScale_apply (e : E ≃ᵃⁱ[ℝ] F) (r : ℝ) (x : E) :
    e (r • x) = e 0 + r • e.linearIsometryEquiv x := by
  have h := e.map_vadd (0 : E) (r • x)
  simpa only [vadd_eq_add, add_zero, map_smul, add_comm] using h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem laplacian_comp_affineScale (e : E ≃ᵃⁱ[ℝ] F) (r : ℝ)
    {u : F → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u (e (r • x))) :
    Δ (fun y ↦ u (e (r • y))) x = r^2 * Δ u (e (r • x)) := by
  let L := r • e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let g : F → ℝ := fun y ↦ u (e 0 + y)
  have hL (y : E) : e (r • y) = e 0 + L y := affineScale_apply e r y
  have hg : ContDiffAt ℝ 2 g (L x) := by
    rw [hL x] at hu
    exact hu.comp _ (by fun_prop : ContDiffAt ℝ 2 (fun y : F ↦ e 0 + y) (L x))
  obtain ⟨D, hD, hx, hgD⟩ := hg.contDiffOn' le_rfl (by simp)
  have hdiff := iteratedFDeriv_comp_right_open L hD (f := g) (by simpa using hgD) hx
  have hshift : iteratedFDeriv ℝ 2 g (L x) = iteratedFDeriv ℝ 2 u (e (r • x)) := by
    rw [hL]
    exact iteratedFDeriv_comp_add_left (f := u) 2 (e 0) (L x)
  have hcomp : (fun y ↦ u (e (r • y))) = g ∘ L := by
    ext y
    rw [hL]
    rfl
  let b := stdOrthonormalBasis ℝ E
  rw [hcomp, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e.linearIsometryEquiv)]
  dsimp only
  rw [hdiff, hshift, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (fun j : Fin 2 ↦ L (![b i, b i] j)) =
      fun j : Fin 2 ↦ r • (![(b.map e.linearIsometryEquiv) i, (b.map e.linearIsometryEquiv) i] j) := by
    funext j
    fin_cases j <;> rfl
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hv,
    ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Pullback by a rigid motion and a uniform dilation preserves harmonicity. -/
theorem harmonicAt_comp_affineScale (e : E ≃ᵃⁱ[ℝ] F) (r : ℝ)
    {u : F → ℝ} {x : E} (hu : HarmonicAt u (e (r • x))) :
    HarmonicAt (fun y ↦ u (e (r • y))) x := by
  let φ : E → F := fun y ↦ e (r • y)
  have hφ : Continuous φ := e.continuous.comp (continuous_const_smul r)
  have hφd : ContDiff ℝ 2 φ := by
    simp only [φ, affineScale_apply]
    have he := e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 2)
    exact contDiff_const.add (he.const_smul r)
  refine ⟨hu.1.comp x hφd.contDiffAt, ?_⟩
  filter_upwards [hφ.continuousAt.tendsto.eventually hu.eventually] with y hy
  change HarmonicAt u (e (r • y)) at hy
  rw [laplacian_comp_affineScale e r hy.1, Filter.EventuallyEq.eq_of_nhds hy.2]
  simp

/-- The physical axial line through the chart center. -/
def wedgeChartAxis (e : WedgePoint ≃ᵃⁱ[ℝ] F) : Set F :=
  Set.range (fun t : ℝ ↦ e (WithLp.toLp 2 (0, t)))

omit [FiniteDimensional ℝ F] in
/-- Physical distance to the axial line is the scaled transverse radius. -/
theorem infDist_wedgeChartAxis (e : WedgePoint ≃ᵃⁱ[ℝ] F) {r : ℝ}
    (hr : 0 < r) (x : WedgePoint) :
    Metric.infDist (e (r • x)) (wedgeChartAxis e) = r * ‖x.fst‖ := by
  have hd (t : ℝ) : dist (e (r • x)) (e (WithLp.toLp 2 (0, t))) ^ 2 =
      (r * ‖x.fst‖) ^ 2 + (r * x.snd - t) ^ 2 := by
    rw [e.dist_map, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp [abs_of_pos hr, smul_eq_mul]
  have hne : (wedgeChartAxis e).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (s := wedgeChartAxis e) (x := e (r • x))
      (show e (WithLp.toLp 2 (0, r * x.snd)) ∈ wedgeChartAxis e from ⟨_, rfl⟩)
    apply h.trans
    have hh := hd (r * x.snd)
    rw [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hh
    exact (sq_le_sq₀ dist_nonneg (mul_nonneg hr.le (norm_nonneg _))).mp hh.le
  · apply (Metric.le_infDist hne).mpr
    rintro y ⟨t, rfl⟩
    exact (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) dist_nonneg).mp (by
      rw [hd]
      exact le_add_of_nonneg_right (sq_nonneg _))

/-- Physical midplane estimate when the chart sends the closed cylinder, its interior,
and its walls into the corresponding regions of the harmonic problem. -/
theorem wedgeChart_decay_on_midplane (e : WedgePoint ≃ᵃⁱ[ℝ] F)
    {r θ M : ℝ} {u : F → ℝ} {K D W : Set F} (hr : 0 < r)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 3 * Real.pi / 4) (hM : 0 ≤ M)
    (hK : Set.MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderClosed θ 0) K)
    (hD : Set.MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderOpen θ 0) D)
    (hW : Set.MapsTo (fun y : WedgePoint ↦ e (r • y))
      (wedgeCylinderClosed θ 0 ∩ {y | ‖y.fst‖ * Real.cos θ = y.fst.re}) W)
    (hc : ContinuousOn u K) (hu : HarmonicOnNhd u D)
    (hbound : ∀ y ∈ K, u y ≤ M) (hwall : ∀ y ∈ W, u y ≤ 0)
    {x : WedgePoint} (hx : x ∈ wedgeCylinderClosed θ 0) (hs : x.snd = 0) :
    u (e (r • x)) ≤ M * (2 / wedgeAngularMin) *
      (Metric.infDist (e (r • x)) (wedgeChartAxis e) / r) ^ (3 / 5 : ℝ) := by
  have hcont : Continuous (fun y : WedgePoint ↦ e (r • y)) :=
    e.continuous.comp (continuous_const_smul r)
  have hc' : ContinuousOn (fun y : WedgePoint ↦ u (e (r • y))) (wedgeCylinderClosed θ 0) :=
    hc.comp hcont.continuousOn hK
  have hu' : HarmonicOnNhd (fun y : WedgePoint ↦ u (e (r • y))) (wedgeCylinderOpen θ 0) :=
    fun y hy ↦ harmonicAt_comp_affineScale e r (hu _ (hD hy))
  rw [infDist_wedgeChartAxis e hr, mul_comm r, mul_div_cancel_right₀ _ hr.ne']
  exact wedgeCylinder_decay_on_midplane hθ₀ hθ hM hc' hu'
    (fun y hy ↦ hbound _ (hK hy)) (fun y hy hyWall ↦ hwall _ (hW ⟨hy, hyWall⟩)) hx hs

end PhysicalChart

end ABG4.Rellich
