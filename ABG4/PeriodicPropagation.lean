module

public import ABG4.TaperedGenerator
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

namespace ABG4.PeriodicPropagation
open Set Filter InnerProductSpace
open scoped Topology ContDiff Laplacian

open Periodic (Phase Space)

noncomputable abbrev period : ℝ := 2*Real.pi

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

/-- A physical point with the prescribed phases and vertical coordinate. -/
noncomputable def point (p : Phase) (z : ℝ) : Space :=
  WithLp.toLp 2 ![p.1, (p.2+p.1/2)/(Real.sqrt 3/2), z]

@[simp] theorem point_zero (p : Phase) (z : ℝ) : point p z 0 = p.1 := rfl
@[simp] theorem point_one (p : Phase) (z : ℝ) :
    point p z 1 = (p.2+p.1/2)/(Real.sqrt 3/2) := rfl
@[simp] theorem point_height (p : Phase) (z : ℝ) : point p z 2 = z := rfl

private theorem sqrt_three_ne : Real.sqrt (3:ℝ) ≠ 0 :=
  (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)).ne'

@[simp] theorem phase_point (p : Phase) (z : ℝ) : Periodic.phase (point p z) = p := by
  apply Prod.ext
  · rfl
  · simp only [Periodic.phase, point_zero, point_one]
    field_simp [sqrt_three_ne]
    ring

@[simp] theorem point_phase (x : Space) : point (Periodic.phase x) (x 2) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · rfl
  · change ((-x 0/2+Real.sqrt 3*x 1/2)+x 0/2)/(Real.sqrt 3/2) = x 1
    field_simp [sqrt_three_ne]
    ring
  · rfl

theorem point_continuous : Continuous (fun q : Phase × ℝ => point q.1 q.2) := by
  unfold point
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.comp continuous_fst
  · change Continuous (fun q : Phase × ℝ => (q.1.2+q.1.1/2)/(Real.sqrt 3/2))
    fun_prop (disch := positivity)
  · exact continuous_snd

theorem phase_continuous : Continuous Periodic.phase := by
  have hc (i : Fin 3) : Continuous (fun x : Space => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  unfold Periodic.phase
  fun_prop

/-- Translate by an integer vector of phase periods. -/
noncomputable def translate (p : Phase) (i j : ℤ) : Phase :=
  (p.1+(i:ℝ)*period,p.2+(j:ℝ)*period)

def PhasePeriodic (T : Phase → ℝ) : Prop :=
  ∀ p i j, T (translate p i j) = T p

def HorizontallyPeriodic (f : Space → ℝ) : Prop :=
  ∀ p z i j, f (point (translate p i j) z) = f (point p z)

private theorem phase_remainder (x : ℝ) :
    ∃ y ∈ Icc 0 period, ∃ i : ℤ, x = y+(i:ℝ)*period := by
  let i := ⌊x/period⌋
  let y := x-(i:ℝ)*period
  have hlo : (i:ℝ)*period ≤ x := (le_div_iff₀ period_pos).mp (Int.floor_le _)
  have hhi : x < ((i:ℝ)+1)*period := (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one _)
  exact ⟨y,⟨sub_nonneg.mpr hlo, by dsimp only [y]; linarith only [hhi]⟩,i,by dsimp only [y]; ring⟩

theorem phase_reduce (p : Phase) :
    ∃ q ∈ (Icc 0 period ×ˢ Icc 0 period), ∃ i j : ℤ, p = translate q i j := by
  obtain ⟨u,hu,i,hi⟩ := phase_remainder p.1
  obtain ⟨v,hv,j,hj⟩ := phase_remainder p.2
  exact ⟨(u,v),⟨hu,hv⟩,i,j,Prod.ext hi hj⟩

/-- A compact fundamental section suffices for the minimum argument on the
periodic strip. The local obstruction is the strict minimum test for the
height-square perturbation. -/
theorem nonneg_above_of_no_local_min {T : Phase → ℝ} {f : Space → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hf : Continuous f) (hper : HorizontallyPeriodic f)
    (hlow : ∀ p, 0 ≤ f (point p (T p)))
    (htop : ∀ a : ℝ, ∃ H > a, ∀ p, 0 ≤ f (point p H))
    (hstrict : ∀ H η : ℝ, 0 < η → ∀ x : Space, T (Periodic.phase x) < x 2 →
      ¬ IsLocalMin (fun y : Space => f y+η*(H^2-(y 2)^2)) x) :
    ∀ x : Space, T (Periodic.phase x) ≤ x 2 → 0 ≤ f x := by
  intro x hx
  by_contra! hneg
  obtain ⟨H,hH,hupper⟩ := htop (x 2)
  let η := -f x/(H^2+1)
  have hη : 0 < η := div_pos (neg_pos.mpr hneg) (by positivity)
  let g (y : Space) := f y+η*(H^2-(y 2)^2)
  have hg : Continuous g := by
    have hz : Continuous (fun y : Space => y 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    unfold g
    fun_prop
  have hgper : HorizontallyPeriodic g := by
    intro p z i j
    simp only [g, point_height, hper p z i j]
  have hgneg : g x < 0 := by
    have he : η*(H^2+1) = -f x := div_mul_cancel₀ _ (by positivity)
    have hp := mul_nonneg hη.le (sq_nonneg (x 2))
    dsimp only [g]
    nlinarith only [he, hp, hη]
  let S : Set (Phase × ℝ) :=
    ((Icc 0 period ×ˢ Icc 0 period) ×ˢ Icc 0 H) ∩ {q | T q.1 ≤ q.2}
  have hS : IsCompact S :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
      (isClosed_le (hT.comp continuous_fst) continuous_snd)
  have wrap (y : Space) (hy₀ : T (Periodic.phase y) ≤ y 2) (hy₁ : y 2 ≤ H) :
      ∃ q ∈ S, g (point q.1 q.2) = g y := by
    obtain ⟨p,hp,i,j,hpEq⟩ := phase_reduce (Periodic.phase y)
    have hphy : T p = T (Periodic.phase y) := by rw [hpEq, hTper p i j]
    have hpr : T p ≤ y 2 := hphy.trans_le hy₀
    refine ⟨(p,y 2), ⟨⟨hp,⟨(hT₀ _).trans hy₀,hy₁⟩⟩,hpr⟩, ?_⟩
    have he : point (translate p i j) (y 2) = y := hpEq ▸ point_phase y
    rw [← hgper p (y 2) i j, he]
  obtain ⟨q₀,hq₀,hq₀g⟩ := wrap x hx hH.le
  have hcont : Continuous (fun q : Phase × ℝ => g (point q.1 q.2)) :=
    hg.comp point_continuous
  obtain ⟨q,hq,hqMin⟩ := hS.exists_isMinOn ⟨q₀,hq₀⟩ hcont.continuousOn
  let X := point q.1 q.2
  have hmin (y : Space) (hy₀ : T (Periodic.phase y) ≤ y 2) (hy₁ : y 2 ≤ H) :
      g X ≤ g y := by
    obtain ⟨r,hr,hrg⟩ := wrap y hy₀ hy₁
    rw [← hrg]
    exact hqMin hr
  have hXneg : g X < 0 := (hmin x hx hH.le).trans_lt hgneg
  have hqHeight : q.2 ∈ Icc 0 H := hq.1.2
  have hqLower : T q.1 ≤ q.2 := hq.2
  have hpad : 0 ≤ η*(H^2-q.2^2) :=
    mul_nonneg hη.le (sub_nonneg.mpr
      ((sq_le_sq₀ hqHeight.1 (hqHeight.1.trans hqHeight.2)).mpr hqHeight.2))
  have hStrictLower : T q.1 < q.2 := by
    refine lt_of_le_of_ne hqLower (fun he => ?_)
    have hh : 0 ≤ f X := by simpa only [X, ← he] using hlow q.1
    exact (not_lt_of_ge (by simpa only [g, X, point_height] using add_nonneg hh hpad)) hXneg
  have hStrictUpper : q.2 < H := by
    refine lt_of_le_of_ne hqHeight.2 (fun he => ?_)
    have hh : 0 ≤ f X := by simpa only [X, he] using hupper q.1
    exact (not_lt_of_ge (by simpa only [g, X, point_height] using add_nonneg hh hpad)) hXneg
  have hopen : IsOpen {y : Space | T (Periodic.phase y) < y 2 ∧ y 2 < H} := by
    have hZ : Continuous (fun y : Space => y 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    exact (isOpen_lt (hT.comp phase_continuous) hZ).inter (isOpen_lt hZ continuous_const)
  have hX : X ∈ {y : Space | T (Periodic.phase y) < y 2 ∧ y 2 < H} := by
    simpa only [mem_ofPred_eq, X, phase_point, point_height] using ⟨hStrictLower,hStrictUpper⟩
  have hXloc : IsLocalMin g X := by
    filter_upwards [hopen.mem_nhds hX] with y hy
    exact hmin y hy.1.le hy.2.le
  exact hstrict H η hη X hX.1 hXloc

private theorem line_second {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (x v : Space) :
    iteratedDeriv 2 (fun t : ℝ => f (x+t • v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v,v] := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have Gd : ContDiff ℝ 2 (fun y => f (x+y)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv 2 ((fun y => f (x+y)) ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right Gd 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero, iteratedFDeriv_comp_add_left, add_zero]
  congr 1
  ext i
  fin_cases i <;> simp [L]

private theorem second_nonneg_of_local_min {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hmin : IsLocalMin f 0) : 0 ≤ iteratedDeriv 2 f 0 := by
  by_contra! h
  let d := iteratedDeriv 2 f 0
  let c := -d/4
  have hc : 0 < c := div_pos (neg_pos.mpr h) (by norm_num)
  let g (t : ℝ) := f t + c*t^2
  have hq : ContDiff ℝ 2 (fun t : ℝ => c*t^2) := contDiff_const.mul (contDiff_id.pow 2)
  have hfd : deriv f 0 = 0 := hmin.deriv_eq_zero
  have hg₁ : deriv g 0 = 0 := by
    rw [← iteratedDeriv_one]
    have hF₁ : ContDiffAt ℝ 1 f 0 := hf.contDiffAt.of_le (by norm_num)
    have hQ₁ : ContDiffAt ℝ 1 (fun t : ℝ => c*t^2) 0 := hq.contDiffAt.of_le (by norm_num)
    change iteratedDeriv 1 (fun t : ℝ => f t + c*t^2) 0 = 0
    norm_num [iteratedDeriv_fun_add hF₁ hQ₁, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_one, hfd]
  have hg₂ : iteratedDeriv 2 g 0 < 0 := by
    change iteratedDeriv 2 (fun t : ℝ => f t + c*t^2) 0 < 0
    norm_num [iteratedDeriv_fun_add hf.contDiffAt hq.contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, c, d]
    linarith only [h]
  have hmax : IsLocalMax g 0 := by
    have hgc : ContinuousAt g 0 := (hf.add hq).continuous.continuousAt
    apply isLocalMax_of_deriv_deriv_neg ?_ hg₁ hgc
    change iteratedDeriv (1+1) g 0 < 0 at hg₂
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hg₂
  have hfL : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t := nhdsWithin_le_nhds hmin
  have hgU : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ g 0 := nhdsWithin_le_nhds hmax
  have hex : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ f 0 ≤ f t ∧ g t ≤ g 0 := by
    filter_upwards [self_mem_nhdsWithin, hfL, hgU] with t ht hl hu
    exact ⟨ht,hl,hu⟩
  obtain ⟨t,ht,hl,hu⟩ := hex.exists
  have hp := mul_pos hc (sq_pos_of_pos ht)
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hu
  linarith only [hl,hu,hp]

theorem laplacian_nonneg_of_local_min {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    {x : Space} (hx : IsLocalMin f x) : 0 ≤ (Δ f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_nonneg
  intro i _
  rw [← line_second hf]
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hline : ContDiff ℝ 2 (fun t : ℝ => x+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  apply second_nonneg_of_local_min (hf.comp hline)
  have hm : IsLocalMin f (x+(0:ℝ) • v) := by simpa only [zero_smul, add_zero] using hx
  exact hm.comp_continuous (g := fun t : ℝ => x+t • v) hline.continuous.continuousAt

private theorem iteratedDeriv_line_sq (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a+t*b)^2) 0 = 2*b^2 := by
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b t := by
    simpa [add_comm] using (((hasDerivAt_id t).mul_const b).const_add a)
  have he : deriv (fun t : ℝ => (a+t*b)^2) = fun t => 2*b*(a+t*b) := by
    funext t
    have hd : HasDerivAt (fun t : ℝ => (a+t*b)^2) _ t := (ha t).pow 2
    rw [hd.deriv]
    ring
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he,
    ((ha 0).const_mul (2*b)).deriv]
  ring

private theorem height_sq_contDiff : ContDiff ℝ 2 (fun y : Space => (y 2)^2) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff).pow 2

@[simp] theorem laplacian_height_sq (x : Space) :
    (Δ (fun y : Space => (y 2)^2)) x = 2 := by
  have hdiag (v : Space) : iteratedFDeriv ℝ 2 (fun y : Space => (y 2)^2) x ![v,v] =
      2*(v 2)^2 := by
    rw [← line_second height_sq_contDiff]
    change iteratedDeriv 2 (fun t : ℝ => (x 2+t*v 2)^2) 0 = _
    exact iteratedDeriv_line_sq _ _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three, hdiag, EuclideanSpace.basisFun_apply]
  norm_num

/-- A smooth harmonic function with nonnegative data at the graph and on
arbitrarily high horizontal planes is nonnegative throughout the periodic epigraph. -/
theorem nonneg_above_graph {T : Phase → ℝ} {f : Space → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hf : ContDiff ℝ 2 f) (hper : HorizontallyPeriodic f)
    (hLap : ∀ x : Space, T (Periodic.phase x) < x 2 → (Δ f) x = 0)
    (hlow : ∀ p, 0 ≤ f (point p (T p)))
    (htop : ∀ a : ℝ, ∃ H > a, ∀ p, 0 ≤ f (point p H)) :
    ∀ x : Space, T (Periodic.phase x) ≤ x 2 → 0 ≤ f x := by
  refine nonneg_above_of_no_local_min hT hTper hT₀ hf.continuous hper hlow htop ?_
  intro H η hη x hx hmin
  have hq : ContDiff ℝ 2 (fun y : Space => (H^2-(y 2)^2)) :=
    contDiff_const.sub height_sq_contDiff
  let b (y : Space) := η • (H^2-(y 2)^2)
  have hb : ContDiff ℝ 2 b := hq.const_smul η
  have he : (Δ b) x = -2*η := by
    have hb' : b = η • (fun y : Space => H^2-(y 2)^2) := rfl
    rw [hb', laplacian_smul η hq.contDiffAt]
    change η • (Δ ((fun _ : Space => H^2) - fun y : Space => (y 2)^2)) x = _
    rw [(contDiffAt_const (c := H^2)).laplacian_sub height_sq_contDiff.contDiffAt,
      laplacian_const, Pi.zero_apply, laplacian_height_sq, smul_eq_mul]
    ring
  have hnon := laplacian_nonneg_of_local_min (hf.add hb) hmin
  change 0 ≤ (Δ (f+b)) x at hnon
  rw [hf.contDiffAt.laplacian_add hb.contDiffAt, hLap x hx, he, zero_add] at hnon
  linarith only [hη, hnon]


private theorem physicalG_contDiff_analytic : ContDiff ℝ ω Periodic.physicalG := by
  have hc (i : Fin 3) : ContDiff ℝ ω (fun x : Space => x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
  unfold Periodic.physicalG
  apply ContDiff.add (by fun_prop)
  apply ContDiff.sum
  intro m _
  apply ContDiff.sum
  intro k _
  unfold Periodic.physicalMode
  fun_prop

/-- One application of the physical Fréchet derivative to a constant vector. -/
noncomputable def derivative (v : Space) (x : Space) : ℝ :=
  fderiv ℝ Periodic.physicalG x v

theorem derivative_contDiff (v : Space) : ContDiff ℝ 2 (derivative v) :=
  (physicalG_contDiff_analytic.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const

private theorem directional_laplacian_commute {f : Space → ℝ} (hf : ContDiff ℝ ω f)
    (x v : Space) :
    (Δ (fun y => fderiv ℝ f y v)) x = fderiv ℝ (Δ f) x v := by
  have hD : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by simp)
  have h2 := hf.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_top (2:ℕ∞))
  have hdiag (u : Space) : iteratedFDeriv ℝ 2 (fun y => fderiv ℝ f y v) x ![u,u] =
      fderiv ℝ (fun y => iteratedFDeriv ℝ 2 f y ![u,u]) x v := by
    let eval := ContinuousLinearMap.apply ℝ ℝ v
    change iteratedFDeriv ℝ 2 (eval ∘ fderiv ℝ f) x ![u,u] = _
    rw [eval.iteratedFDeriv_comp_left hD.contDiffAt (i := 2) le_rfl]
    change iteratedFDeriv ℝ 2 (fderiv ℝ f) x ![u,u] v = _
    have hsnoc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 2) (f := f) (x := x)
      (Fin.snoc ![u,u] v)
    rw [Fin.init_snoc, Fin.snoc_last] at hsnoc
    rw [← hsnoc]
    have hswap := (hf.contDiffAt (x := x)).iteratedFDeriv_comp_perm (![v,u,u] : Fin 3 → Space)
      (Equiv.swap (0 : Fin 3) 2)
    have he : (![v,u,u] : Fin 3 → Space) ∘ Equiv.swap (0 : Fin 3) 2 = Fin.snoc ![u,u] v := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [he] at hswap
    rw [hswap]
    exact (h2 x).iteratedFDeriv_succ_apply_left'
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hLap : Δ f = fun y => ∑ i, iteratedFDeriv ℝ 2 f y ![e i,e i] :=
    laplacian_eq_iteratedFDeriv_orthonormalBasis f e
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, hLap]
  rw [fderiv_fun_sum (fun i _ => (h2 x).continuousMultilinear_apply_const ![e i,e i]), sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hdiag (e i))

theorem derivative_laplacian (v : Space) : Δ (derivative v) = 0 := by
  have hLap : Δ Periodic.physicalG = 0 :=
    funext (fun x => (Periodic.physicalG_harmonic x (mem_univ x)).2.eq_of_nhds)
  funext x
  change (Δ (fun y : Space => fderiv ℝ Periodic.physicalG y v)) x = 0
  rw [directional_laplacian_commute physicalG_contDiff_analytic, hLap]
  simp


theorem derivative_in_phase (v x : Space) :
    derivative v x = Periodic.directional (Periodic.phase v,v 2) (Periodic.phase x) (x 2) := by
  have he : Periodic.phaseCoordinates v = (Periodic.phase v,v 2) := by
    simp [Periodic.phaseCoordinates, Periodic.phase]
    ring
  rw [derivative, Periodic.physicalG_fderiv, ContinuousLinearMap.comp_apply, he, Periodic.directional]

private noncomputable def modeAngle (k : ℤ × ℤ) (p : Phase) : ℝ :=
  (k.1:ℝ)*p.1+(k.2:ℝ)*p.2

private noncomputable def modeDirectional (k : ℤ × ℤ) (m : ℕ) (v : Phase × ℝ)
    (p : Phase) (z : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (m:ℝ)*z) *
    ((-Real.sqrt (m:ℝ)*v.2)*Real.cos (modeAngle k p) -
      modeAngle k v.1*Real.sin (modeAngle k p))

private theorem phase_line_deriv {a b : ℝ} :
    HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
  simpa [add_comm] using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a)

private theorem modeDirectional_deriv (k : ℤ × ℤ) (m : ℕ) (v : Phase × ℝ)
    (p : Phase) (z : ℝ) :
    HasDerivAt (fun t : ℝ => Periodic.phaseMode k m
      (p.1+t*v.1.1,p.2+t*v.1.2) (z+t*v.2)) (modeDirectional k m v p z) 0 := by
  have hE := (phase_line_deriv (a := -Real.sqrt (m:ℝ)*z) (b := -Real.sqrt (m:ℝ)*v.2)).exp
  have hC := (phase_line_deriv (a := modeAngle k p) (b := modeAngle k v.1)).cos
  have he :
      (fun t : ℝ => Real.exp (-Real.sqrt (m:ℝ)*z + t*(-Real.sqrt (m:ℝ)*v.2)) *
        Real.cos (modeAngle k p+t*modeAngle k v.1)) =
      fun t : ℝ => Periodic.phaseMode k m (p.1+t*v.1.1,p.2+t*v.1.2) (z+t*v.2) := by
    funext t
    unfold Periodic.phaseMode modeAngle
    congr 2 <;> ring
  convert hE.mul hC using 1
  · exact he.symm
  · simp only [modeDirectional, zero_mul, add_zero]
    ring

private theorem directional_eq_sum (v : Phase × ℝ) (p : Phase) (z : ℝ) :
    Periodic.directional v p z = v.2 + ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
      Periodic.weight m*modeDirectional k m v p z := by
  have hl : HasDerivAt (fun t : ℝ => (p,z)+t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (p,z)
  have hc := (Periodic.G_smooth.differentiable (n := 1) (by norm_num) (p,z)).hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ => Periodic.G (p.1+t*v.1.1,p.2+t*v.1.2) (z+t*v.2))
      (Periodic.directional v p z) 0 := by
    have hc' : HasFDerivAt (fun w : Phase × ℝ => Periodic.G w.1 w.2)
        (fderiv ℝ (fun w : Phase × ℝ => Periodic.G w.1 w.2) (p,z)) ((p,z)+(0:ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hc
    exact hc'.comp_hasDerivAt 0 hl
  apply hL.unique
  unfold Periodic.G
  apply ((phase_line_deriv (a := z) (b := v.2)).sub_const (523/500:ℝ)).add
  exact HasDerivAt.fun_sum (fun m _ => HasDerivAt.fun_sum (fun k _ =>
    (modeDirectional_deriv k m v p z).const_mul (Periodic.weight m)))

private theorem modeAngle_translate (k : ℤ × ℤ) (p : Phase) (i j : ℤ) :
    modeAngle k (translate p i j) =
      modeAngle k p + ((k.1*i+k.2*j : ℤ):ℝ)*period := by
  unfold modeAngle translate
  push_cast
  ring

theorem directional_translate (v : Phase × ℝ) (p : Phase) (z : ℝ) (i j : ℤ) :
    Periodic.directional v (translate p i j) z = Periodic.directional v p z := by
  simp only [directional_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  rw [modeDirectional, modeDirectional, modeAngle_translate,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem derivative_periodic (v : Space) : HorizontallyPeriodic (derivative v) := by
  intro p z i j
  rw [derivative_in_phase, derivative_in_phase, phase_point, phase_point, point_height, point_height,
    directional_translate]


private noncomputable def modeAmplitude (k : ℤ × ℤ) (m : ℕ) (v : Phase × ℝ) : ℝ :=
  |(-Real.sqrt (m:ℝ))*v.2| + |modeAngle k v.1|

private theorem modeDirectional_abs_le {m : ℕ} (hm : 1 ≤ m) (k : ℤ × ℤ)
    (v : Phase × ℝ) (p : Phase) {z : ℝ} (hz : 0 ≤ z) :
    |modeDirectional k m v p z| ≤ modeAmplitude k m v*Real.exp (-z) := by
  have hs : 1 ≤ Real.sqrt (m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hE := Real.exp_le_exp.mpr (neg_le_neg (show z ≤ Real.sqrt (m:ℝ)*z from
    (one_mul z).symm.trans_le (mul_le_mul_of_nonneg_right hs hz)))
  have hA : 0 ≤ modeAmplitude k m v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [modeDirectional, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-Real.sqrt (m:ℝ)*z)*modeAmplitude k m v := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [modeAmplitude]
      calc
        _ ≤ |(-Real.sqrt (m:ℝ)*v.2)*Real.cos (modeAngle k p)| +
            |modeAngle k v.1*Real.sin (modeAngle k p)| := by
          simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le
            ((-Real.sqrt (m:ℝ)*v.2)*Real.cos (modeAngle k p))
            (-(modeAngle k v.1*Real.sin (modeAngle k p)))
        _ ≤ _ := by
          apply add_le_add
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    _ ≤ _ := by
      rw [mul_comm (modeAmplitude k m v), neg_mul]
      exact mul_le_mul_of_nonneg_right hE hA

private noncomputable def amplitude (v : Phase × ℝ) : ℝ :=
  ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
    |Periodic.weight m| * modeAmplitude k m v

private theorem directional_decay (v : Phase × ℝ) (p : Phase) {z : ℝ} (hz : 0 ≤ z) :
    |Periodic.directional v p z-v.2| ≤ amplitude v*Real.exp (-z) := by
  rw [directional_eq_sum, add_sub_cancel_left]
  calc
    _ ≤ ∑ m ∈ Periodic.shells, |∑ k ∈ Periodic.modes m,
        Periodic.weight m*modeDirectional k m v p z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
        (|Periodic.weight m| * modeAmplitude k m v)*Real.exp (-z) := by
      apply Finset.sum_le_sum
      intro m hm
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, mul_assoc]
      have hm₁ : 1 ≤ m := by
        simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact mul_le_mul_of_nonneg_left (modeDirectional_abs_le hm₁ k v p hz) (abs_nonneg _)
    _ = _ := by simp only [amplitude, Finset.sum_mul]

/-- Uniform convergence in phase of the physical directional derivative to
the derivative of the leading affine vertical term. -/
theorem derivative_uniform_limit (v : Space) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z in atTop, ∀ p : Phase, |derivative v (point p z)-v 2| < ρ := by
  let V : Phase × ℝ := (Periodic.phase v,v 2)
  have ht : Tendsto (fun z => amplitude V*Real.exp (-z)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero :
        Tendsto (fun z => amplitude V*Real.exp (-z)) atTop (𝓝 (amplitude V*0)))
  filter_upwards [ht.eventually (Iio_mem_nhds hρ), eventually_ge_atTop (0:ℝ)] with z hz hZ p
  rw [derivative_in_phase, phase_point, point_height]
  exact (directional_decay V p hZ).trans_lt hz


noncomputable def verticalVector : Space := WithLp.toLp 2 ![0,0,1]

@[simp] theorem verticalVector_height : verticalVector 2 = 1 := rfl

theorem derivative_vertical (x : Space) :
    derivative verticalVector x = Periodic.vertical (Periodic.phase x) (x 2) := by
  rw [derivative_in_phase, Periodic.vertical]
  have he : Periodic.phase verticalVector = (0,0) := by
    unfold Periodic.phase
    change ((0:ℝ), -(0:ℝ)/2+Real.sqrt 3*0/2) = (0,0)
    norm_num
  rw [he, verticalVector_height]

theorem derivative_neg (v x : Space) : derivative (-v) x = -derivative v x :=
  map_neg (fderiv ℝ Periodic.physicalG x) v

/-- Any strict lower bound below the asymptotic slope one propagates
from the periodic root to the whole epigraph. -/
theorem vertical_lower_above_graph {T : Phase → ℝ} {c : ℝ} (hc : c < 1)
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hboundary : ∀ p, c ≤ Periodic.vertical p (T p)) :
    ∀ p z, T p ≤ z → c ≤ Periodic.vertical p z := by
  let f : Space → ℝ := derivative verticalVector - (fun _ : Space => c)
  have hf : ContDiff ℝ 2 f := (derivative_contDiff _).sub contDiff_const
  have hfper : HorizontallyPeriodic f := by
    intro p z i j
    change derivative verticalVector (point (translate p i j) z)-c = derivative verticalVector (point p z)-c
    rw [derivative_periodic]
  have hfLap (x : Space) : (Δ f) x = 0 := by
    change (Δ (derivative verticalVector - (fun _ : Space => c))) x = 0
    rw [(derivative_contDiff verticalVector).contDiffAt.laplacian_sub contDiffAt_const,
      derivative_laplacian,laplacian_const]
    simp
  have hb (p : Phase) : 0 ≤ f (point p (T p)) := by
    change 0 ≤ derivative verticalVector (point p (T p))-c
    rw [derivative_vertical, phase_point, point_height]
    exact sub_nonneg.mpr (hboundary p)
  have htop (a : ℝ) : ∃ H > a, ∀ p, 0 ≤ f (point p H) := by
    obtain ⟨H,hH,habove⟩ := ((eventually_gt_atTop a).and
      (derivative_uniform_limit verticalVector (sub_pos.mpr hc))).exists
    refine ⟨H,hH,fun p => ?_⟩
    have hh := (abs_lt.mp (habove p)).1
    change 0 ≤ derivative verticalVector (point p H)-c
    rw [verticalVector_height] at hh
    linarith only [hh]
  intro p z hz
  have h := nonneg_above_graph hT hTper hT₀ hf hfper (fun x _ => hfLap x)
    hb htop (point p z) (by simpa only [phase_point, point_height] using hz)
  change 0 ≤ derivative verticalVector (point p z)-c at h
  rw [derivative_vertical, phase_point, point_height] at h
  exact sub_nonneg.mp h

private theorem horizontal_upper_above_graph {T : Phase → ℝ} {L : ℝ} (hL : 0 < L)
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (v : Space) (hv : v 2 = 0)
    (hboundary : ∀ p, derivative v (point p (T p)) ≤
      L*Periodic.vertical p (T p)*‖v‖) :
    ∀ p z, T p ≤ z → derivative v (point p z) ≤ L*Periodic.vertical p z*‖v‖ := by
  by_cases hv₀ : v = 0
  · subst v
    intro p z _
    simp [derivative]
  let r := L*‖v‖
  have hr : 0 < r := mul_pos hL (norm_pos_iff.mpr hv₀)
  let f : Space → ℝ := r • derivative verticalVector - derivative v
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun x : Space => r • derivative verticalVector x - derivative v x)
    exact ((derivative_contDiff verticalVector).const_smul r).sub (derivative_contDiff v)
  have hfper : HorizontallyPeriodic f := by
    intro p z i j
    change r*derivative verticalVector (point (translate p i j) z)-derivative v (point (translate p i j) z) =
      r*derivative verticalVector (point p z)-derivative v (point p z)
    rw [derivative_periodic, derivative_periodic]
  have hfLap (x : Space) : (Δ f) x = 0 := by
    change (Δ (r • derivative verticalVector - derivative v)) x = 0
    have hg : ContDiff ℝ 2 (r • derivative verticalVector) :=
      (derivative_contDiff verticalVector).const_smul r
    rw [hg.contDiffAt.laplacian_sub (derivative_contDiff v).contDiffAt,
      laplacian_smul r (derivative_contDiff _).contDiffAt, derivative_laplacian, derivative_laplacian]
    simp
  have hb (p : Phase) : 0 ≤ f (point p (T p)) := by
    change 0 ≤ r*derivative verticalVector (point p (T p))-derivative v (point p (T p))
    rw [derivative_vertical, phase_point, point_height]
    apply sub_nonneg.mpr
    simpa only [r, mul_right_comm] using hboundary p
  have htop (a : ℝ) : ∃ H > a, ∀ p, 0 ≤ f (point p H) := by
    have hvUpper := derivative_uniform_limit v (show 0 < r/2 by positivity)
    have hzLower := derivative_uniform_limit verticalVector (show 0 < (1/2:ℝ) by norm_num)
    obtain ⟨H,hH,hV,hZ⟩ := ((eventually_gt_atTop a).and (hvUpper.and hzLower)).exists
    refine ⟨H,hH,fun p => ?_⟩
    have h₁ := (abs_lt.mp (hV p)).2
    have h₂ := (abs_lt.mp (hZ p)).1
    rw [hv, sub_zero] at h₁
    rw [verticalVector_height] at h₂
    have hhalf : 1/2 ≤ derivative verticalVector (point p H) := by linarith only [h₂]
    have hhalf' := mul_le_mul_of_nonneg_left hhalf hr.le
    change 0 ≤ r*derivative verticalVector (point p H)-derivative v (point p H)
    linarith only [h₁,hhalf']
  intro p z hz
  have h := nonneg_above_graph hT hTper hT₀ hf hfper (fun x _ => hfLap x)
    hb htop (point p z) (by simpa only [phase_point, point_height] using hz)
  change 0 ≤ r*derivative verticalVector (point p z)-derivative v (point p z) at h
  rw [derivative_vertical, phase_point, point_height] at h
  simpa only [r, mul_right_comm] using sub_nonneg.mp h

/-- A bound on the Euclidean horizontal-to-vertical derivative ratio on the
periodic graph propagates to all higher points, for either sign of every
horizontal directional derivative. -/
theorem horizontal_ratio_above_graph {T : Phase → ℝ} {L : ℝ} (hL : 0 < L)
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hboundary : ∀ p (v : Space), v 2 = 0 → |derivative v (point p (T p))| ≤
      L*Periodic.vertical p (T p)*‖v‖) :
    ∀ p z, T p ≤ z → ∀ v : Space, v 2 = 0 →
      |derivative v (point p z)| ≤ L*Periodic.vertical p z*‖v‖ := by
  intro p z hz v hv
  have hpos := horizontal_upper_above_graph hL hT hTper hT₀ v hv
    (fun q => (abs_le.mp (hboundary q v hv)).2) p z hz
  have hv' : (-v) 2 = 0 := by change -(v 2) = 0; rw [hv, neg_zero]
  have hneg := horizontal_upper_above_graph hL hT hTper hT₀ (-v) hv'
    (fun q => (abs_le.mp (hboundary q (-v) hv')).2) p z hz
  rw [derivative_neg, norm_neg] at hneg
  exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩


theorem vertical_one_eighth_above_graph {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hboundary : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p)) :
    ∀ p z, T p ≤ z → (1/8:ℝ) ≤ Periodic.vertical p z :=
  vertical_lower_above_graph (by norm_num) hT hTper hT₀ hboundary

theorem horizontal_ratio_79_above_graph {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hT₀ : ∀ p, 0 ≤ T p)
    (hboundary : ∀ p (v : Space), v 2 = 0 → |derivative v (point p (T p))| ≤
      (79/100:ℝ)*Periodic.vertical p (T p)*‖v‖) :
    ∀ p z, T p ≤ z → ∀ v : Space, v 2 = 0 →
      |derivative v (point p z)| ≤ (79/100:ℝ)*Periodic.vertical p z*‖v‖ :=
  horizontal_ratio_above_graph (by norm_num) hT hTper hT₀ hboundary

theorem taper_data_of_boundary {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p)) :
    TaperedGenerator.PeriodicGraphData T :=
  ⟨hRoot, hRange, fun p z hz => (by norm_num : 0 < (1/8:ℝ)).trans_le
    (vertical_one_eighth_above_graph hT hTper (fun p => (hRange p).1) hVertical p z hz.1)⟩

/-- Extend a planar variation to the corresponding Euclidean horizontal
variation in the physical Fourier field. -/
noncomputable def horizontalVector (v : Harmonic.Ambient 2) : Space :=
  WithLp.toLp 2 ![v.ofLp 0,v.ofLp 1,0]

@[simp] theorem horizontalVector_height (v : Harmonic.Ambient 2) : horizontalVector v 2 = 0 := rfl

@[simp] theorem horizontalVector_norm (v : Harmonic.Ambient 2) : ‖horizontalVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change v.ofLp 0^2+v.ofLp 1^2+(0:ℝ)^2 = v.ofLp 0^2+v.ofLp 1^2
  ring

private theorem point_scaled (x : Harmonic.Ambient 2) (z : ℝ) :
    point (TaperedGenerator.scaledPhase x) (z/TaperedGenerator.epsilon+2) =
      TaperedGenerator.scaledPoint x z := by
  have he₁ : Periodic.phase (TaperedGenerator.scaledPoint x z) =
      TaperedGenerator.scaledPhase x := rfl
  have he₂ : TaperedGenerator.scaledPoint x z 2 = z/TaperedGenerator.epsilon+2 := rfl
  rw [← he₁, ← he₂, point_phase]

theorem scaledG_horizontal_derivative (x v : Harmonic.Ambient 2) (z : ℝ) :
    fderiv ℝ (fun y => TaperedGenerator.scaledG y z) x v =
      derivative (horizontalVector v) (TaperedGenerator.scaledPoint x z) := by
  let ε := TaperedGenerator.epsilon
  have hε : 0 < ε := TaperedGenerator.epsilon_pos
  let X := TaperedGenerator.scaledPoint x z
  let V := horizontalVector v
  let U := ε⁻¹ • V
  have hline (t : ℝ) : TaperedGenerator.scaledPoint (x+t • v) z = X+t • U := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change (x.ofLp 0+t*v.ofLp 0)/ε = x.ofLp 0/ε+t*(ε⁻¹*v.ofLp 0)
      field_simp [hε.ne']
    · change (x.ofLp 1+t*v.ofLp 1)/ε = x.ofLp 1/ε+t*(ε⁻¹*v.ofLp 1)
      field_simp [hε.ne']
    · change z/ε+2 = z/ε+2+t*(ε⁻¹*0)
      simp
  have ha : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hb : HasDerivAt (fun t : ℝ => X+t • U) U 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const U).const_add X
  have hcurve : ContDiff ℝ 2 (fun y : Harmonic.Ambient 2 => (y,z)) :=
    contDiff_id.prodMk contDiff_const
  have hg : HasFDerivAt (fun y => TaperedGenerator.scaledG y z)
      (fderiv ℝ (fun y => TaperedGenerator.scaledG y z) x) (x+(0:ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((TaperedGenerator.scaledG_contDiff.comp hcurve).differentiable (by norm_num) x).hasFDerivAt
  have hgp : HasFDerivAt Periodic.physicalG (fderiv ℝ Periodic.physicalG X) (X+(0:ℝ) • U) := by
    rw [zero_smul, add_zero]
    exact (physicalG_contDiff_analytic.differentiable (by simp) X).hasFDerivAt
  have htarget := (hgp.comp_hasDerivAt 0 hb).const_mul ε
  have he : (fun t => ε*(Periodic.physicalG ∘ (fun s : ℝ => X+s • U)) t) =
      (fun y => TaperedGenerator.scaledG y z) ∘ (fun s : ℝ => x+s • v) := by
    funext t
    change ε*Periodic.physicalG (X+t • U) = ε*Periodic.physicalG (TaperedGenerator.scaledPoint (x+t • v) z)
    rw [hline]
  rw [he] at htarget
  have hh := (hg.comp_hasDerivAt 0 ha).unique htarget
  rw [hh]
  change ε*(fderiv ℝ Periodic.physicalG X) (ε⁻¹ • V) =
    (fderiv ℝ Periodic.physicalG X) V
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- Boundary estimates alone suffice for the published periodic-to-tapered
slope interface. The rounded profile itself is supplied by the tapered module. -/
theorem taper_slope_from_boundary {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p (v : Space), v 2 = 0 → |derivative v (point p (T p))| ≤
      (79/100:ℝ)*Periodic.vertical p (T p)*‖v‖)
    (x : Harmonic.Ambient 2) :
    ‖fderiv ℝ (TaperedGenerator.taperRoot (taper_data_of_boundary hT hTper hRange hRoot hVertical)) x‖ ≤
      (4/5:ℝ) := by
  let h := taper_data_of_boundary hT hTper hRange hRoot hVertical
  let p := TaperedGenerator.scaledPhase x
  let z := TaperedGenerator.taperRoot h x
  let t := z/TaperedGenerator.epsilon+2
  have ht : T p ≤ t := by
    have hlo := (TaperedGenerator.taperRoot_spec h x).1.1
    have hh := div_le_div_of_nonneg_right hlo TaperedGenerator.epsilon_pos.le
    have he := TaperedGenerator.lowerRoot_unscale T x
    change T p ≤ z/TaperedGenerator.epsilon+2
    linarith only [hh,he]
  apply TaperedGenerator.taperRoot_slope_of_periodic_bounds h hT x
  · exact vertical_one_eighth_above_graph hT hTper (fun p => (hRange p).1) hVertical p t ht
  · intro v
    change |fderiv ℝ (fun y => TaperedGenerator.scaledG y z) x v| ≤
      (79/100:ℝ)*Periodic.vertical p t*‖v‖
    rw [scaledG_horizontal_derivative, ← point_scaled]
    simpa only [horizontalVector_norm] using horizontal_ratio_79_above_graph hT hTper
      (fun p => (hRange p).1) hRatio p t ht (horizontalVector v) (horizontalVector_height v)


/-- The phase jet yields the Euclidean horizontal derivative by the reciprocal
coordinate change. -/
theorem derivative_horizontal_formula (p : Phase) (z : ℝ) (v : Space) (hv : v 2 = 0) :
    derivative v (point p z) =
      (Periodic.phaseU p z-Periodic.phaseV p z/2)*v 0 +
      (Real.sqrt 3/2*Periodic.phaseV p z)*v 1 := by
  rw [derivative_in_phase, phase_point, point_height]
  have he : (Periodic.phase v,v 2) =
      v 0 • (((1,0),0) : Phase × ℝ) +
      (-(v 0)/2+Real.sqrt 3*v 1/2) • (((0,1),0) : Phase × ℝ) := by
    ext <;> simp [Periodic.phase,hv]
  simp only [Periodic.directional, Periodic.phaseU, Periodic.phaseV, he, map_add, map_smul,
    smul_eq_mul]
  ring

/-- A squared horizontal bound on the interval phase jet certifies the
coordinate-independent physical boundary inequality used by propagation. -/
theorem horizontal_ratio_of_phase_jet (p : Phase) (z : ℝ) (v : Space) (hv : v 2 = 0)
    {L : ℝ} (hbound₀ : 0 ≤ L*Periodic.vertical p z)
    (hbound :
      (Periodic.phaseU p z-Periodic.phaseV p z/2)^2+(3/4:ℝ)*Periodic.phaseV p z^2 ≤
        (L*Periodic.vertical p z)^2) :
    |derivative v (point p z)| ≤ L*Periodic.vertical p z*‖v‖ := by
  let a := Periodic.phaseU p z-Periodic.phaseV p z/2
  let b := Real.sqrt 3/2*Periodic.phaseV p z
  have hs : (Real.sqrt (3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = (3/4:ℝ)*Periodic.phaseV p z^2 := by
    unfold b
    calc
      _ = (Real.sqrt (3:ℝ))^2/4*Periodic.phaseV p z^2 := by ring
      _ = _ := by rw [hs]
  have hc : a^2+b^2 ≤ (L*Periodic.vertical p z)^2 := by
    simpa only [a,hb] using hbound
  have hn : ‖v‖^2 = (v 0)^2+(v 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hv]
    ring
  have hd : (a*v 0+b*v 1)^2 ≤ (a^2+b^2)*‖v‖^2 := by
    rw [hn]
    nlinarith only [sq_nonneg (a*v 1-b*v 0)]
  rw [derivative_horizontal_formula p z v hv]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hbound₀ (norm_nonneg _))).mp
  rw [sq_abs, mul_pow]
  exact hd.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- Interval estimates on the three phase derivatives at the periodic root
suffice for the tapered slope bound. -/
theorem taper_slope_from_phase_jet {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T) (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p,
      (Periodic.phaseU p (T p)-Periodic.phaseV p (T p)/2)^2+(3/4:ℝ)*Periodic.phaseV p (T p)^2 ≤
        ((79/100:ℝ)*Periodic.vertical p (T p))^2)
    (x : Harmonic.Ambient 2) :
    ‖fderiv ℝ (TaperedGenerator.taperRoot (taper_data_of_boundary hT hTper hRange hRoot hVertical)) x‖ ≤
      (4/5:ℝ) := by
  apply taper_slope_from_boundary hT hTper hRange hRoot hVertical _ x
  intro p v hv
  exact horizontal_ratio_of_phase_jet p (T p) v hv
    (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/8).trans (hVertical p))) (hRatio p)


end ABG4.PeriodicPropagation
