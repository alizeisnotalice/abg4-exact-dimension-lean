module

public import ABG4.PeriodicGenerator
public import ABG4.RoundedGenerator
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace ABG4.TaperedGenerator
open Set Filter Harmonic
open scoped Topology ContDiff

abbrev epsilon : ℝ := (Certificate.eps : ℝ)
abbrev width : ℝ := (Certificate.w : ℝ)
abbrev core : ℝ := (Certificate.a : ℝ)

theorem epsilon_pos : 0 < epsilon := by norm_num [Certificate.eps]
theorem width_pos : 0 < width := by norm_num [Certificate.w]
theorem core_pos : 0 < core := by norm_num [Certificate.a]

/-- Quintic transition of the R42 taper on the normalized interval. -/
noncomputable def quintic (s : ℝ) : ℝ := 1-10*s^3+15*s^4-6*s^5

private theorem quintic_nonneg {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : 0 ≤ quintic s := by
  have he : quintic s = (1-s)^3*(1+3*s+6*s^2) := by unfold quintic; ring
  rw [he]
  have hs := h.1
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h.2) _) (by positivity)

private theorem quintic_le_one {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : quintic s ≤ 1 := by
  have he : 1-quintic s = s^3*(1+3*(1-s)+6*(1-s)^2) := by unfold quintic; ring
  have hs : 0 ≤ 1-s := sub_nonneg.mpr h.2
  have ht := mul_nonneg (pow_nonneg h.1 3)
    (show 0 ≤ 1+3*(1-s)+6*(1-s)^2 by positivity)
  exact sub_nonneg.mp (he ▸ ht)

private theorem quintic_zero : quintic 0 = 1 := by norm_num [quintic]
private theorem quintic_one : quintic 1 = 0 := by norm_num [quintic]

/-- The quintic is extended by its constant endpoint values. -/
noncomputable def smoothstep (s : ℝ) : ℝ := quintic (max 0 (min 1 s))

theorem smoothstep_of_nonpos {s : ℝ} (h : s ≤ 0) : smoothstep s = 1 := by
  rw [smoothstep, max_eq_left ((min_le_right _ _).trans h), quintic_zero]

theorem smoothstep_of_one_le {s : ℝ} (h : 1 ≤ s) : smoothstep s = 0 := by
  rw [smoothstep, min_eq_left h, max_eq_right zero_le_one, quintic_one]

theorem smoothstep_of_mem_Icc {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) :
    smoothstep s = quintic s := by
  rw [smoothstep, min_eq_right h.2, max_eq_right h.1]

theorem smoothstep_bounds (s : ℝ) : smoothstep s ∈ Icc (0:ℝ) 1 := by
  have h : max 0 (min 1 s) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  exact ⟨quintic_nonneg h, quintic_le_one h⟩

theorem smoothstep_continuous : Continuous smoothstep := by
  unfold smoothstep quintic
  have ht : Continuous (fun s : ℝ => max 0 (min 1 s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((continuous_const.sub (continuous_const.mul (ht.pow 3))).add
    (continuous_const.mul (ht.pow 4))).sub (continuous_const.mul (ht.pow 5))

noncomputable def positivePower (n : ℕ) (x : ℝ) : ℝ := (max x 0)^n

private theorem positivePower_continuous (n : ℕ) : Continuous (positivePower n) :=
  (continuous_id.max continuous_const).pow n

theorem positivePower_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (positivePower (n+2)) ((↑(n+2) : ℝ)*positivePower (n+1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : (↑(n+2) : ℝ)*positivePower (n+1) x = 0 := by
      simp [positivePower, max_eq_right hx.le, pow_succ]
    rw [he]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [positivePower, max_eq_right (le_of_lt hy), pow_succ]
  · have hd : HasDerivAt (fun y : ℝ => y^(n+2)) 0 0 := by
      simpa [show n+2-1 = n+1 by omega, pow_succ] using (hasDerivAt_pow (n+2) (0:ℝ))
    have hl : HasDerivWithinAt (positivePower (n+2)) 0 (Iic 0) 0 := by
      refine ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt).congr_of_mem
        (fun y hy => ?_) self_mem_Iic
      simp [positivePower, max_eq_right hy, pow_succ]
    have hr : HasDerivWithinAt (positivePower (n+2)) 0 (Ici 0) 0 := by
      refine hd.hasDerivWithinAt.congr_of_mem (fun y hy => ?_) self_mem_Ici
      simp [positivePower, max_eq_left hy]
    simpa [Iic_union_Ici, positivePower, pow_succ] using hl.union hr
  · have he : positivePower (n+1) x = x^(n+2-1) := by
      rw [positivePower, max_eq_left hx.le, show n+2-1 = n+1 by omega]
    rw [he]
    apply (hasDerivAt_pow (n+2) x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [positivePower, max_eq_left (le_of_lt hy)]

private theorem positivePower_contDiff_one (n : ℕ) : ContDiff ℝ 1 (positivePower (n+2)) := by
  have he : deriv (positivePower (n+2)) = fun x => (↑(n+2) : ℝ)*positivePower (n+1) x :=
    funext (fun x => (positivePower_hasDeriv n x).deriv)
  rw [contDiff_one_iff_deriv, he]
  exact ⟨fun x => (positivePower_hasDeriv n x).differentiableAt,
    continuous_const.mul (positivePower_continuous (n+1))⟩

theorem positivePower_contDiff_two (n : ℕ) : ContDiff ℝ 2 (positivePower (n+3)) := by
  have he : deriv (positivePower (n+3)) = fun x => (↑(n+3) : ℝ)*positivePower (n+2) x :=
    funext (fun x => (positivePower_hasDeriv (n+1) x).deriv)
  rw [show (2:ℕ∞ω) = 1+1 by rfl, contDiff_succ_iff_deriv, he]
  exact ⟨fun x => (positivePower_hasDeriv (n+1) x).differentiableAt,
    by simp, contDiff_const.mul (positivePower_contDiff_one n)⟩

private theorem smoothstep_powers : smoothstep = fun s =>
      1-10*positivePower 3 s+15*positivePower 4 s-6*positivePower 5 s
        +10*positivePower 3 (s-1)+15*positivePower 4 (s-1)+6*positivePower 5 (s-1) := by
  funext s
  rcases le_total s 0 with hl | h₀
  · rw [smoothstep_of_nonpos hl]
    have hm : s-1 ≤ 0 := by linarith only [hl]
    simp [positivePower, max_eq_right hl, max_eq_right hm]
  · rcases le_total s 1 with h₁ | hr
    · rw [smoothstep_of_mem_Icc ⟨h₀,h₁⟩]
      simp [positivePower, max_eq_left h₀, max_eq_right (sub_nonpos.mpr h₁), quintic]
    · rw [smoothstep_of_one_le hr]
      simp only [positivePower, max_eq_left h₀, max_eq_left (sub_nonneg.mpr hr)]
      ring

/-- The saturated quintic is twice continuously differentiable at both seams. -/
theorem smoothstep_contDiff : ContDiff ℝ 2 smoothstep := by
  rw [smoothstep_powers]
  have h3 : ContDiff ℝ 2 (positivePower 3) := positivePower_contDiff_two 0
  have h4 : ContDiff ℝ 2 (positivePower 4) := positivePower_contDiff_two 1
  have h5 : ContDiff ℝ 2 (positivePower 5) := positivePower_contDiff_two 2
  have hs : ContDiff ℝ 2 (fun s : ℝ => s-1) := contDiff_id.sub contDiff_const
  exact (((((contDiff_const.sub (contDiff_const.mul h3)).add
    (contDiff_const.mul h4)).sub (contDiff_const.mul h5)).add
    (contDiff_const.mul (h3.comp hs))).add (contDiff_const.mul (h4.comp hs))).add
    (contDiff_const.mul (h5.comp hs))

private theorem smoothstep_deriv_eq (s : ℝ) :
    deriv smoothstep s =
      -30*positivePower 2 s+60*positivePower 3 s-30*positivePower 4 s
        +30*positivePower 2 (s-1)+60*positivePower 3 (s-1)+30*positivePower 4 (s-1) := by
  rw [smoothstep_powers]
  have hs := (hasDerivAt_id s).sub_const 1
  have h3 := (positivePower_hasDeriv 1 s).const_mul 10
  have h4 := (positivePower_hasDeriv 2 s).const_mul 15
  have h5 := (positivePower_hasDeriv 3 s).const_mul 6
  have h3' := ((positivePower_hasDeriv 1 (s-1)).comp s hs).const_mul 10
  have h4' := ((positivePower_hasDeriv 2 (s-1)).comp s hs).const_mul 15
  have h5' := ((positivePower_hasDeriv 3 (s-1)).comp s hs).const_mul 6
  have he := ((((((hasDerivAt_const s (1:ℝ)).sub h3).add h4).sub h5).add h3').add h4').add h5'
  change HasDerivAt (fun t =>
      1-10*positivePower 3 t+15*positivePower 4 t-6*positivePower 5 t
        +10*positivePower 3 (t-1)+15*positivePower 4 (t-1)+6*positivePower 5 (t-1)) _ s at he
  rw [he.deriv]
  norm_num
  ring

/-- The exact uniform normalized slope bound of the saturated quintic. -/
theorem smoothstep_deriv_bound (s : ℝ) : |deriv smoothstep s| ≤ 15/8 := by
  rw [smoothstep_deriv_eq]
  rcases le_total s 0 with hs | h₀
  · have hs' : s-1 ≤ 0 := by linarith only [hs]
    norm_num [positivePower, max_eq_right hs, max_eq_right hs']
  · rcases le_total s 1 with h₁ | hs
    · have he :
          -30*positivePower 2 s+60*positivePower 3 s-30*positivePower 4 s
            +30*positivePower 2 (s-1)+60*positivePower 3 (s-1)+30*positivePower 4 (s-1) =
          -30*(s*(1-s))^2 := by
        simp [positivePower, max_eq_left h₀, max_eq_right (sub_nonpos.mpr h₁)]
        ring
      rw [he, abs_mul, abs_of_neg (by norm_num : (-30:ℝ) < 0), abs_of_nonneg (sq_nonneg _)]
      have hh : s*(1-s) ≤ 1/4 := by nlinarith only [sq_nonneg (s-1/2)]
      have hsq := (sq_le_sq₀ (mul_nonneg h₀ (sub_nonneg.mpr h₁)) (by norm_num : 0 ≤ (1/4:ℝ))).mpr hh
      nlinarith only [hsq]
    · have he :
          -30*positivePower 2 s+60*positivePower 3 s-30*positivePower 4 s
            +30*positivePower 2 (s-1)+60*positivePower 3 (s-1)+30*positivePower 4 (s-1) = 0 := by
        simp only [positivePower, max_eq_left h₀, max_eq_left (sub_nonneg.mpr hs)]
        ring
      rw [he]
      norm_num

private theorem smoothstep_second_eq (s : ℝ) :
    deriv (deriv smoothstep) s =
      -60*positivePower 1 s+180*positivePower 2 s-120*positivePower 3 s
        +60*positivePower 1 (s-1)+180*positivePower 2 (s-1)+120*positivePower 3 (s-1) := by
  rw [show deriv smoothstep = _ from funext smoothstep_deriv_eq]
  have hs := (hasDerivAt_id s).sub_const 1
  have h2 := (positivePower_hasDeriv 0 s).const_mul 30
  have h3 := (positivePower_hasDeriv 1 s).const_mul 60
  have h4 := (positivePower_hasDeriv 2 s).const_mul 30
  have h2' := ((positivePower_hasDeriv 0 (s-1)).comp s hs).const_mul 30
  have h3' := ((positivePower_hasDeriv 1 (s-1)).comp s hs).const_mul 60
  have h4' := ((positivePower_hasDeriv 2 (s-1)).comp s hs).const_mul 30
  have he := (((((h2.neg.add h3).sub h4).add h2').add h3').add h4')
  have hFun : (fun t =>
      -30*positivePower 2 t+60*positivePower 3 t-30*positivePower 4 t
        +30*positivePower 2 (t-1)+60*positivePower 3 (t-1)+30*positivePower 4 (t-1)) =
      ((((((-fun y => 30*positivePower 2 y) + fun y => 60*positivePower 3 y) -
        fun y => 30*positivePower 4 y) + fun y => 30*(positivePower 2 ∘ fun x => id x-1) y) +
          fun y => 60*(positivePower 3 ∘ fun x => id x-1) y) +
            fun y => 30*(positivePower 4 ∘ fun x => id x-1) y) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply, id_eq]
    ring
  rw [hFun, he.deriv]
  norm_num
  ring

theorem smoothstep_second_bound (s : ℝ) : |deriv (deriv smoothstep) s| ≤ 15 := by
  rw [smoothstep_second_eq]
  rcases le_total s 0 with hs | h₀
  · have hs' : s-1 ≤ 0 := by linarith only [hs]
    norm_num [positivePower, max_eq_right hs, max_eq_right hs']
  · rcases le_total s 1 with h₁ | hs
    · have he :
          -60*positivePower 1 s+180*positivePower 2 s-120*positivePower 3 s
            +60*positivePower 1 (s-1)+180*positivePower 2 (s-1)+120*positivePower 3 (s-1) =
          -60*(s*(1-s))*(1-2*s) := by
        simp [positivePower, max_eq_left h₀, max_eq_right (sub_nonpos.mpr h₁)]
        ring
      rw [he, abs_mul, abs_mul, abs_of_neg (by norm_num : (-60:ℝ) < 0),
        abs_of_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁))]
      have hquad : s*(1-s) ≤ 1/4 := by nlinarith only [sq_nonneg (s-1/2)]
      have hlin : |1-2*s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_right (by positivity) hlin).trans (by linarith)
    · have he :
          -60*positivePower 1 s+180*positivePower 2 s-120*positivePower 3 s
            +60*positivePower 1 (s-1)+180*positivePower 2 (s-1)+120*positivePower 3 (s-1) = 0 := by
        simp only [positivePower, max_eq_left h₀, max_eq_left (sub_nonneg.mpr hs)]
        ring
      rw [he, abs_zero]
      norm_num

/-- The one-coordinate cutoff with the published core and transition width. -/
noncomputable def axisCutoff (t : ℝ) : ℝ := smoothstep ((|t|-core)/width)

/-- Product cutoff on the two horizontal coordinates of the parent square. -/
noncomputable def cutoff (x : Ambient 2) : ℝ :=
  axisCutoff (x.ofLp 0)*axisCutoff (x.ofLp 1)

theorem axisCutoff_eq_one {t : ℝ} (ht : |t| ≤ core) : axisCutoff t = 1 :=
  smoothstep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) width_pos.le)

theorem axisCutoff_eq_zero {t : ℝ} (ht : core+width ≤ |t|) : axisCutoff t = 0 := by
  apply smoothstep_of_one_le
  rw [le_div_iff₀ width_pos, one_mul]
  linarith only [ht]

theorem cutoff_bounds (x : Ambient 2) : cutoff x ∈ Icc (0:ℝ) 1 := by
  have h₀ := smoothstep_bounds ((|x.ofLp 0|-core)/width)
  have h₁ := smoothstep_bounds ((|x.ofLp 1|-core)/width)
  exact ⟨mul_nonneg h₀.1 h₁.1, (mul_le_mul_of_nonneg_right h₀.2 h₁.1).trans (by simpa only [one_mul] using h₁.2)⟩

theorem cutoff_eq_one {x : Ambient 2} (h₀ : |x.ofLp 0| ≤ core)
    (h₁ : |x.ofLp 1| ≤ core) : cutoff x = 1 := by
  rw [cutoff, axisCutoff_eq_one h₀, axisCutoff_eq_one h₁, one_mul]

theorem cutoff_eq_zero {x : Ambient 2}
    (hx : core+width ≤ |x.ofLp 0| ∨ core+width ≤ |x.ofLp 1|) : cutoff x = 0 := by
  rcases hx with h | h
  · rw [cutoff, axisCutoff_eq_zero h, zero_mul]
  · rw [cutoff, axisCutoff_eq_zero h, mul_zero]

theorem cutoff_continuous : Continuous cutoff := by
  have hAxis : Continuous axisCutoff :=
    smoothstep_continuous.comp ((continuous_abs.sub continuous_const).div_const _)
  exact (hAxis.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).mul
    (hAxis.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem axisCutoff_contDiff : ContDiff ℝ 2 axisCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    have hnb : ∀ᶠ s in 𝓝 (0:ℝ), |s| < core :=
      (continuous_abs.tendsto' (0:ℝ) 0 abs_zero).eventually (eventually_lt_nhds core_pos)
    exact hnb.mono (fun s hs => axisCutoff_eq_one hs.le)
  · exact smoothstep_contDiff.contDiffAt.comp t
      (((contDiffAt_abs ht).sub contDiffAt_const).div contDiffAt_const width_pos.ne')

theorem cutoff_contDiff : ContDiff ℝ 2 cutoff :=
  (axisCutoff_contDiff.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff).mul
  (axisCutoff_contDiff.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff)

theorem axisCutoff_deriv_bound (t : ℝ) : |deriv axisCutoff t| ≤ (15/8)/width := by
  have by_sign (a : ℝ) (ha : HasDerivAt (fun y : ℝ => |y|) a t) (ha₁ : |a| = 1) :
      |deriv axisCutoff t| ≤ (15/8)/width := by
    have hs := ((smoothstep_contDiff.differentiable (by norm_num)) ((|t|-core)/width)).hasDerivAt
    have hh : HasDerivAt axisCutoff
        (deriv smoothstep ((|t|-core)/width)*(a/width)) t :=
      hs.comp t ((ha.sub_const core).div_const width)
    rw [hh.deriv, abs_mul, abs_div, ha₁, abs_of_pos width_pos, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (smoothstep_deriv_bound _) width_pos.le
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact by_sign (-1) (hasDerivAt_abs_neg ht) (by norm_num)
  · have hl : HasDerivAt axisCutoff 0 0 := by
      apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      have hnb : ∀ᶠ s in 𝓝 (0:ℝ), |s| < core :=
        (continuous_abs.tendsto' (0:ℝ) 0 abs_zero).eventually (eventually_lt_nhds core_pos)
      exact hnb.mono (fun s hs => axisCutoff_eq_one hs.le)
    rw [hl.deriv, abs_zero]
    exact div_nonneg (by norm_num) width_pos.le
  · exact by_sign 1 (hasDerivAt_abs_pos ht) (by norm_num)

/-- The actual one-coordinate taper has the inverse-square-width curvature bound. -/
theorem axisCutoff_second_bound (t : ℝ) : |deriv (deriv axisCutoff) t| ≤ 15 / width^2 := by
  have hconst (a : ℝ) (ha : |a| = 1)
      (hNear : ∀ᶠ s in nhds t, axisCutoff s = smoothstep ((a*s-core)/width)) :
      |deriv (deriv axisCutoff) t| ≤ 15/width^2 := by
    let q := fun s : ℝ => (a*s-core)/width
    have hq (s : ℝ) : HasDerivAt q (a/width) s := by
      simpa [q] using (((hasDerivAt_id s).const_mul a).sub_const core).div_const width
    have he : deriv (smoothstep ∘ q) = fun s => deriv smoothstep (q s) * (a/width) := by
      funext s
      exact ((smoothstep_contDiff.differentiable (by norm_num) (q s)).hasDerivAt.comp s (hq s)).deriv
    have hD : DifferentiableAt ℝ (deriv smoothstep) (q t) := by
      have hS := smoothstep_contDiff
      rw [show (2 : ℕ∞ω) = 1+1 by rfl, contDiff_succ_iff_deriv] at hS
      exact hS.2.2.differentiable (by norm_num) _
    change axisCutoff =ᶠ[nhds t] smoothstep ∘ q at hNear
    have hf : HasDerivAt (fun s => deriv smoothstep (q s) * (a/width))
        ((deriv (deriv smoothstep) (q t) * (a/width)) * (a/width)) t := by
      simpa only [Function.comp_apply] using (hD.hasDerivAt.comp t (hq t)).mul_const (a/width)
    rw [hNear.deriv.deriv_eq, he, hf.deriv]
    simp only [abs_mul, abs_div, abs_of_pos width_pos, ha]
    calc
      _ ≤ (15 * (1/width)) * (1/width) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (smoothstep_second_bound _) (one_div_nonneg.mpr width_pos.le))
          (one_div_nonneg.mpr width_pos.le)
      _ = _ := by ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine hconst (-1) (by norm_num) ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 0 := hs
    rw [axisCutoff, abs_of_neg hs']
    ring_nf
  · have hnb : axisCutoff =ᶠ[nhds (0:ℝ)] fun _ => 1 := by
      filter_upwards [(continuous_abs.tendsto' (0:ℝ) 0 abs_zero).eventually
        (eventually_lt_nhds core_pos)] with s hs
      exact axisCutoff_eq_one hs.le
    rw [hnb.deriv.deriv_eq]
    simp [show 0 ≤ (15 : ℝ) / width^2 by positivity]
  · refine hconst 1 (by norm_num) ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    rw [axisCutoff, abs_of_pos hs', one_mul]

private theorem axisCutoff_horizontal_deriv (k : Fin 2) (x v : Ambient 2) :
    fderiv ℝ (fun y : Ambient 2 => axisCutoff (y.ofLp k)) x v =
      v.ofLp k*deriv axisCutoff (x.ofLp k) := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) k
  have hd := (axisCutoff_contDiff.differentiable (by norm_num) (x.ofLp k)).hasFDerivAt
  have hp : HasFDerivAt (axisCutoff ∘ p) ((fderiv ℝ axisCutoff (p x)) ∘L p) x :=
    hd.comp x p.hasFDerivAt
  change (fderiv ℝ (axisCutoff ∘ p) x) v = _
  rw [hp.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
  rfl

/-- A uniform Euclidean operator norm bound obtained from the two coordinate
cutoffs and their exact normalized derivative bound. -/
theorem cutoff_fderiv_bound (x : Ambient 2) : ‖fderiv ℝ cutoff x‖ ≤ (15/4)/width := by
  let B := (15/8)/width
  have hB : 0 ≤ B := div_nonneg (by norm_num) width_pos.le
  have hc (k : Fin 2) : axisCutoff (x.ofLp k) ∈ Icc (0:ℝ) 1 :=
    smoothstep_bounds ((|x.ofLp k|-core)/width)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by norm_num) width_pos.le)
  intro v
  have ha (k : Fin 2) :
      |fderiv ℝ (fun y : Ambient 2 => axisCutoff (y.ofLp k)) x v| ≤ B*‖v‖ := by
    rw [axisCutoff_horizontal_deriv, abs_mul, mul_comm]
    exact mul_le_mul (axisCutoff_deriv_bound _) (by simpa using PiLp.norm_apply_le v k)
      (abs_nonneg _) hB
  have hAxis (k : Fin 2) : DifferentiableAt ℝ (fun y : Ambient 2 => axisCutoff (y.ofLp k)) x :=
    (axisCutoff_contDiff.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) k).contDiff).differentiable (by norm_num) x
  let A (k : Fin 2) := fderiv ℝ (fun y : Ambient 2 => axisCutoff (y.ofLp k)) x v
  have he : (fderiv ℝ cutoff x) v =
      axisCutoff (x.ofLp 0)*A 1 + axisCutoff (x.ofLp 1)*A 0 :=
    congrArg (fun D : Ambient 2 →L[ℝ] ℝ => D v)
      ((hAxis 0).hasFDerivAt.mul (hAxis 1).hasFDerivAt).fderiv
  rw [Real.norm_eq_abs, he]
  calc
    _ ≤ axisCutoff (x.ofLp 0)*|A 1| + axisCutoff (x.ofLp 1)*|A 0| := by
      simpa only [abs_mul, abs_of_nonneg (hc 0).1, abs_of_nonneg (hc 1).1] using
        abs_add_le (axisCutoff (x.ofLp 0)*A 1) (axisCutoff (x.ofLp 1)*A 0)
    _ ≤ B*‖v‖+B*‖v‖ := by
      exact add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) (hc 0).2).trans (ha 1))
        ((mul_le_of_le_one_left (abs_nonneg _) (hc 1).2).trans (ha 0))
    _ = (15/4)/width*‖v‖ := by unfold B; ring

/-- The orthonormal spatial point sent into the periodic potential. -/
noncomputable def scaledPoint (x : Ambient 2) (z : ℝ) : Periodic.Space :=
  WithLp.toLp 2 ![x.ofLp 0/epsilon, x.ofLp 1/epsilon, z/epsilon+2]

/-- Phases of the scaled periodic construction with the original two axes. -/
noncomputable def scaledPhase (x : Ambient 2) : Periodic.Phase :=
  (x.ofLp 0/epsilon, -(x.ofLp 0/epsilon)/2 + Real.sqrt 3*(x.ofLp 1/epsilon)/2)

/-- The scaled, vertically shifted actual Fourier potential used in R42. -/
noncomputable def scaledG (x : Ambient 2) (z : ℝ) : ℝ :=
  epsilon*Periodic.physicalG (scaledPoint x z)

theorem scaledG_eq (x : Ambient 2) (z : ℝ) :
    scaledG x z = epsilon*Periodic.G (scaledPhase x) (z/epsilon+2) := by
  rw [scaledG, Periodic.physicalG_eq]
  rfl

private theorem exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 1/7 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 5
  have h7 : (7:ℝ) ≤ Real.exp 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h7

private theorem shell_ge_one {m : ℕ} (hm : m ∈ Periodic.shells) : 1 ≤ m := by
  simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem modes_card_pos {m : ℕ} (hm : m ∈ Periodic.shells) :
    0 < (Periodic.modes m).card := by
  simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem shell_abs_mass {m : ℕ} (hm : m ∈ Periodic.shells) :
    (∑ _k ∈ Periodic.modes m, |Periodic.weight m|) = |(Periodic.numerator m : ℝ)|/10000000 := by
  have hc : (0:ℝ) < (Periodic.modes m).card := by exact_mod_cast modes_card_pos hm
  rw [Finset.sum_const, nsmul_eq_mul, Periodic.weight, abs_div, abs_div,
    abs_of_pos hc, abs_of_pos (by norm_num : (0:ℝ) < 10000000), mul_comm, div_mul_cancel₀ _ hc.ne']

private theorem shell_total_abs_mass :
    ∑ m ∈ Periodic.shells, |(Periodic.numerator m : ℝ)|/10000000 = (48626895:ℝ)/10000000 := by
  norm_num [Periodic.shells, Periodic.numerator, Finset.sum_insert]

private theorem phaseMode_abs_le {m : ℕ} (hm : 1 ≤ m) (k : ℤ × ℤ) (p : Periodic.Phase)
    {z : ℝ} (hz : 2 ≤ z) : |Periodic.phaseMode k m p z| ≤ 1/7 := by
  have hsqrt : 1 ≤ Real.sqrt (m:ℝ) := (Real.one_le_sqrt).mpr (by exact_mod_cast hm)
  have hprod := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ z by linarith only [hz])
  have he : Real.exp (-Real.sqrt (m:ℝ)*z) ≤ Real.exp (-2 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith only [hz,hprod])
  rw [Periodic.phaseMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
    (he.trans exp_neg_two_le)

private theorem periodicTail_abs_le (p : Periodic.Phase) (z B : ℝ)
    (hmode : ∀ m ∈ Periodic.shells, ∀ k, |Periodic.phaseMode k m p z| ≤ B) :
    |∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
      Periodic.weight m*Periodic.phaseMode k m p z| ≤ (48626895:ℝ)/10000000*B := by
  let f (m : ℕ) (k : ℤ × ℤ) := Periodic.weight m*Periodic.phaseMode k m p z
  change |∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m, f m k| ≤ _
  calc
    _ ≤ ∑ m ∈ Periodic.shells, |∑ k ∈ Periodic.modes m, f m k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Periodic.shells, (|(Periodic.numerator m : ℝ)|/10000000)*B := by
      apply Finset.sum_le_sum
      intro m hm
      calc
        _ ≤ ∑ k ∈ Periodic.modes m, |f m k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Periodic.modes m, |Periodic.weight m| * B := by
          apply Finset.sum_le_sum
          intro k _
          dsimp only [f]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmode m hm k) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, shell_abs_mass hm]
    _ = _ := by rw [← Finset.sum_mul, shell_total_abs_mass]

/-- A direct Fourier amplitude bound gives positivity from normalized height
two onward, uniformly in the phase. -/
theorem periodicG_pos_of_two_le (p : Periodic.Phase) {z : ℝ} (hz : 2 ≤ z) :
    0 < Periodic.G p z := by
  have hsum := periodicTail_abs_le p z (1/7) (fun _ hm k =>
    phaseMode_abs_le (shell_ge_one hm) k p hz)
  unfold Periodic.G
  linarith only [hz, (abs_le.mp hsum).1]

/-- The cutoff derivative is multiplied by the difference between the
shifted Fourier potential and the vertical coordinate. -/
theorem scaledG_sub_height_bound (x : Ambient 2) {z : ℝ} (hz : -2*epsilon ≤ z) :
    |scaledG x z-z| ≤ 6*epsilon := by
  have hu : 0 ≤ z/epsilon+2 := by
    have hh := div_le_div_of_nonneg_right hz epsilon_pos.le
    have hl : (-2*epsilon)/epsilon = (-2:ℝ) := mul_div_cancel_right₀ _ epsilon_pos.ne'
    linarith only [hl,hh]
  have hsum := periodicTail_abs_le (scaledPhase x) (z/epsilon+2) 1 (fun m _ k => by
    rw [Periodic.phaseMode, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hExp := Real.exp_le_one_iff.mpr (show (-Real.sqrt (m:ℝ))*(z/epsilon+2) ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hu)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans hExp)
  let S := ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
    Periodic.weight m*Periodic.phaseMode k m (scaledPhase x) (z/epsilon+2)
  have he : scaledG x z-z = epsilon*(2-523/500+S) := by
    rw [scaledG_eq, Periodic.G]
    change epsilon*(z/epsilon+2-523/500+S)-z = _
    field_simp [epsilon_pos.ne']
    ring
  have hA : |2-523/500+S| ≤ (6:ℝ) := by
    have hh := abs_le.mp hsum
    exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  rw [he, abs_mul, abs_of_pos epsilon_pos, mul_comm 6]
  exact mul_le_mul_of_nonneg_left hA epsilon_pos.le

/-- Tapered potential in physical coordinates. -/
noncomputable def field (x : Ambient 2) (z : ℝ) : ℝ :=
  z+cutoff x*(scaledG x z-z)

theorem scaledG_vertical (x : Ambient 2) (z : ℝ) :
    HasDerivAt (scaledG x) (Periodic.vertical (scaledPhase x) (z/epsilon+2)) z := by
  have hs : HasDerivAt (fun t : ℝ => t/epsilon+2) (1/epsilon) z := by
    simpa using ((hasDerivAt_id z).div_const epsilon).add_const 2
  have h := ((Periodic.vertical_deriv (scaledPhase x) (z/epsilon+2)).comp z hs).const_mul epsilon
  have he (t : ℝ) :
      epsilon*(Periodic.vertical (scaledPhase x) t*(1/epsilon)) =
        Periodic.vertical (scaledPhase x) t := by field_simp [epsilon_pos.ne']
  simpa only [Function.comp_apply, he, ← scaledG_eq] using h

/-- Actual vertical derivative of the tapered potential. -/
noncomputable def fieldVertical (x : Ambient 2) (z : ℝ) : ℝ :=
  (1-cutoff x)+cutoff x*Periodic.vertical (scaledPhase x) (z/epsilon+2)

theorem field_vertical (x : Ambient 2) (z : ℝ) :
    HasDerivAt (field x) (fieldVertical x z) z := by
  have h := (hasDerivAt_id z).add (((scaledG_vertical x z).sub
    (hasDerivAt_id z)).const_mul (cutoff x))
  convert h using 1
  · rfl
  · unfold fieldVertical
    ring

theorem scaledPhase_contDiff : ContDiff ℝ 2 scaledPhase := by
  have hc (k : Fin 2) : ContDiff ℝ 2 (fun x : Ambient 2 => x.ofLp k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) k).contDiff
  unfold scaledPhase
  fun_prop (disch := exact epsilon_pos.ne')

theorem scaledG_contDiff : ContDiff ℝ 2 (fun q : Ambient 2 × ℝ => scaledG q.1 q.2) := by
  have hz : ContDiff ℝ 2 (fun q : Ambient 2 × ℝ => q.2/epsilon+2) := by
    fun_prop (disch := exact epsilon_pos.ne')
  have hu := (scaledPhase_contDiff.comp contDiff_fst).prodMk hz
  simpa only [scaledG_eq, Function.comp_apply] using
    (contDiff_const.mul (Periodic.G_smooth.comp hu) :
      ContDiff ℝ 2 (fun q : Ambient 2 × ℝ =>
        epsilon * Periodic.G (scaledPhase q.1) (q.2/epsilon+2)))

theorem field_contDiff : ContDiff ℝ 2 (fun q : Ambient 2 × ℝ => field q.1 q.2) := by
  exact contDiff_snd.add ((cutoff_contDiff.comp contDiff_fst).mul
    (scaledG_contDiff.sub contDiff_snd))

/-- Input exported by the periodic graph certificate and its extension to the
vertical segment up to normalized height two. -/
structure PeriodicGraphData (T : Periodic.Phase → ℝ) : Prop where
  root : ∀ p, Periodic.G p (T p) = 0
  height : ∀ p, T p ∈ Icc (0:ℝ) 2
  vertical_pos : ∀ p z, z ∈ Icc (T p) 2 → 0 < Periodic.vertical p z

/-- The uncut shifted periodic root in physical coordinates. -/
noncomputable def lowerRoot (T : Periodic.Phase → ℝ) (x : Ambient 2) : ℝ :=
  epsilon*(T (scaledPhase x)-2)

theorem lowerRoot_bounds {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    lowerRoot T x ∈ Icc (-2*epsilon) 0 := by
  have hT := h.height (scaledPhase x)
  constructor
  · calc
      -2*epsilon = epsilon*(-2) := by ring
      _ ≤ lowerRoot T x := mul_le_mul_of_nonneg_left (by linarith only [hT.1]) epsilon_pos.le
  · exact mul_nonpos_of_nonneg_of_nonpos epsilon_pos.le (sub_nonpos.mpr hT.2)

@[simp] theorem lowerRoot_unscale (T : Periodic.Phase → ℝ) (x : Ambient 2) :
    lowerRoot T x/epsilon+2 = T (scaledPhase x) := by
  unfold lowerRoot
  field_simp [epsilon_pos.ne']
  ring

theorem scaledG_lowerRoot {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (x : Ambient 2) : scaledG x (lowerRoot T x) = 0 := by
  rw [scaledG_eq, lowerRoot_unscale, h.root, mul_zero]

private theorem unscale_mem {T : Periodic.Phase → ℝ} {x : Ambient 2} {z : ℝ}
    (hz : z ∈ Icc (lowerRoot T x) 0) : z/epsilon+2 ∈ Icc (T (scaledPhase x)) 2 := by
  constructor
  · rw [← lowerRoot_unscale T x]
    linarith only [div_le_div_of_nonneg_right hz.1 epsilon_pos.le]
  · have hh := div_nonpos_of_nonpos_of_nonneg hz.2 epsilon_pos.le
    linarith

theorem scaledG_mono {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    StrictMonoOn (scaledG x) (Icc (lowerRoot T x) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (scaledG_vertical x z).continuousAt.continuousWithinAt)
  intro z hz
  rw [(scaledG_vertical x z).deriv]
  exact h.vertical_pos _ _ (unscale_mem (interior_subset hz))

theorem fieldVertical_pos {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    {x : Ambient 2} {z : ℝ} (hz : z ∈ Icc (lowerRoot T x) 0) :
    0 < fieldVertical x z := by
  have hc := cutoff_bounds x
  have hp := h.vertical_pos _ _ (unscale_mem hz)
  unfold fieldVertical
  rcases eq_or_lt_of_le hc.1 with he | ht
  · rw [← he]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hc.2) (mul_pos ht hp)

theorem field_mono {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    StrictMonoOn (field x) (Icc (lowerRoot T x) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (field_vertical x z).continuousAt.continuousWithinAt)
  intro z hz
  rw [(field_vertical x z).deriv]
  exact fieldVertical_pos h (interior_subset hz)

/-- Existence and uniqueness of the tapered zero on the full vertical segment
between the shifted periodic graph and the old plane. -/
theorem exists_taperRoot {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    ∃! z, z ∈ Icc (lowerRoot T x) 0 ∧ field x z = 0 := by
  have hb := (lowerRoot_bounds h x).2
  have hc := cutoff_bounds x
  have hzero : scaledG x (lowerRoot T x) = 0 := scaledG_lowerRoot h x
  have h0 : 0 ≤ scaledG x 0 := by
    have hh := (scaledG_mono h x).monotoneOn
      (show lowerRoot T x ∈ Icc (lowerRoot T x) 0 from ⟨le_rfl,hb⟩)
      (show (0:ℝ) ∈ Icc (lowerRoot T x) 0 from ⟨hb,le_rfl⟩) hb
    rwa [hzero] at hh
  have hL : field x (lowerRoot T x) ≤ 0 := by
    rw [field, hzero]
    calc
      _ = (1-cutoff x)*lowerRoot T x := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2) hb
  have hR : 0 ≤ field x 0 := by
    rw [field, zero_add, sub_zero]
    exact mul_nonneg hc.1 h0
  have hd : Continuous (field x) :=
    continuous_iff_continuousAt.mpr fun z => (field_vertical x z).continuousAt
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hb hd.continuousOn
    (show (0:ℝ) ∈ Icc (field x (lowerRoot T x)) (field x 0) from ⟨hL,hR⟩)
  exact ⟨z,⟨hz,hz0⟩,fun v hv => (field_mono h x).injOn hv.1 hz (hv.2.trans hz0.symm)⟩

/-- The unique zero in the stated vertical segment. -/
noncomputable def taperRoot {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) : ℝ :=
  (exists_taperRoot h x).exists.choose

theorem taperRoot_spec {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    taperRoot h x ∈ Icc (lowerRoot T x) 0 ∧ field x (taperRoot h x) = 0 :=
  (exists_taperRoot h x).exists.choose_spec

theorem taperRoot_depth {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    taperRoot h x ∈ Icc (-2*epsilon) 0 :=
  ⟨(lowerRoot_bounds h x).1.trans (taperRoot_spec h x).1.1, (taperRoot_spec h x).1.2⟩

theorem taperRoot_core {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) {x : Ambient 2}
    (hx : |x.ofLp 0| ≤ core) (hy : |x.ofLp 1| ≤ core) :
    taperRoot h x = lowerRoot T x := by
  have hr : field x (lowerRoot T x) = 0 := by
    rw [field, cutoff_eq_one hx hy, one_mul, scaledG_lowerRoot h]
    ring
  exact (field_mono h x).injOn (taperRoot_spec h x).1
    ⟨le_rfl, (lowerRoot_bounds h x).2⟩ ((taperRoot_spec h x).2.trans hr.symm)

theorem taperRoot_off_core {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) :
    RoundedGenerator.TaperedSupport (taperRoot h) := by
  intro x hx
  have h0 : field x 0 = 0 := by rw [field, cutoff_eq_zero hx, zero_mul, add_zero]
  exact (field_mono h x).injOn (taperRoot_spec h x).1
    ⟨(lowerRoot_bounds h x).2, le_rfl⟩ ((taperRoot_spec h x).2.trans h0.symm)

theorem lowerRoot_continuous {T : Periodic.Phase → ℝ} (hT : Continuous T) :
    Continuous (lowerRoot T) :=
  continuous_const.mul ((hT.comp scaledPhase_contDiff.continuous).sub continuous_const)

/-- The compact vertical interval and closed root relation give continuity
even at the endpoints of the segment. -/
theorem taperRoot_continuous {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (hT : Continuous T) : Continuous (taperRoot h) := by
  let I := Icc (-2*epsilon) (0:ℝ)
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (x : Ambient 2) : I := ⟨taperRoot h x, taperRoot_depth h x⟩
  have hEq : f.graph =
      {q : Ambient 2 × I | lowerRoot T q.1 ≤ q.2.val} ∩
      {q : Ambient 2 × I | field q.1 q.2.val = 0} := by
    ext q
    change (f q.1 = q.2) ↔ lowerRoot T q.1 ≤ q.2.val ∧ field q.1 q.2.val = 0
    constructor
    · intro he
      have ht : taperRoot h q.1 = q.2.val := congrArg Subtype.val he
      rw [← ht]
      exact ⟨(taperRoot_spec h q.1).1.1, (taperRoot_spec h q.1).2⟩
    · intro hq
      apply Subtype.ext
      exact (field_mono h q.1).injOn (taperRoot_spec h q.1).1 ⟨hq.1,q.2.property.2⟩
        ((taperRoot_spec h q.1).2.trans hq.2.symm)
  have hc : IsClosed f.graph := by
    rw [hEq]
    refine (isClosed_le ((lowerRoot_continuous hT).comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).inter ?_
    exact isClosed_eq
      (field_contDiff.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))) continuous_const
  exact continuous_subtype_val.comp (continuous_of_isClosed_graph hc)

private theorem horizontalVertical_apply (x : Ambient 2) (z : ℝ) (t : ℝ) :
    (fderiv ℝ (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) ∘L
      ContinuousLinearMap.inr ℝ (Ambient 2) ℝ) t = fieldVertical x z*t := by
  let L := fderiv ℝ (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) ∘L
    ContinuousLinearMap.inr ℝ (Ambient 2) ℝ
  have hline : HasDerivAt (fun s : ℝ => (x,s)) (0,1) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  have hd := ((field_contDiff.differentiable (by norm_num)
    (x,z)).hasFDerivAt.comp_hasDerivAt z hline)
  have hL : L 1 = fieldVertical x z :=
    hd.deriv.symm.trans (field_vertical x z).deriv
  change L t = fieldVertical x z*t
  calc
    L t = L (t • (1:ℝ)) := by simp
    _ = t • L 1 := L.map_smul t 1
    _ = _ := by rw [hL]; exact mul_comm _ _

private theorem fieldVertical_invertible {x : Ambient 2} {z : ℝ}
    (hp : fieldVertical x z ≠ 0) :
    (fderiv ℝ (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) ∘L
      ContinuousLinearMap.inr ℝ (Ambient 2) ℝ).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (fieldVertical x z)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro t
    change (fderiv ℝ (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) ∘L
      ContinuousLinearMap.inr ℝ (Ambient 2) ℝ) ((fieldVertical x z)⁻¹*t) = t
    rw [horizontalVertical_apply, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  · apply ContinuousLinearMap.ext
    intro t
    change (fieldVertical x z)⁻¹ *
      ((fderiv ℝ (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) ∘L
      ContinuousLinearMap.inr ℝ (Ambient 2) ℝ) t) = t
    rw [horizontalVertical_apply, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-- Regularity of the segment root follows from the actual tapered derivative
and continuity of the selected periodic graph. -/
theorem taperRoot_contDiff {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (hT : Continuous T) : ContDiff ℝ 2 (taperRoot h) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let z := taperRoot h x
  have hd : ContDiffAt ℝ 2 (fun q : Ambient 2 × ℝ => field q.1 q.2) (x,z) :=
    field_contDiff.contDiffAt
  let hne : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hpos := fieldVertical_pos h (taperRoot_spec h x).1
  let hi₂ := fieldVertical_invertible hpos.ne'
  have hlocal := hd.eventually_apply_eq_iff_implicitFunction hne hi₂
  have ht : Filter.Tendsto (fun y => (y,taperRoot h y)) (nhds x) (nhds (x,z)) :=
    continuousAt_id.prodMk (taperRoot_continuous h hT).continuousAt
  apply (hd.contDiffAt_implicitFunction hne hi₂).congr_of_eventuallyEq
  filter_upwards [ht.eventually hlocal] with y hy
  exact (hy.mp ((taperRoot_spec h y).2.trans (taperRoot_spec h x).2.symm)).symm

theorem field_horizontal_deriv (x : Ambient 2) (z : ℝ) (v : Ambient 2) :
    fderiv ℝ (fun y => field y z) x v =
      cutoff x*fderiv ℝ (fun y => scaledG y z) x v +
        fderiv ℝ cutoff x v*(scaledG x z-z) := by
  have hcurve : ContDiff ℝ 2 (fun y : Ambient 2 => (y,z)) :=
    contDiff_id.prodMk contDiff_const
  let d₁ := fderiv ℝ cutoff x
  let d₂ := fderiv ℝ (fun y => scaledG y z) x
  have hg : HasFDerivAt (fun y => scaledG y z) d₂ x :=
    ((scaledG_contDiff.comp hcurve).differentiable (by norm_num) x).hasFDerivAt
  have hc : HasFDerivAt cutoff d₁ x :=
    (cutoff_contDiff.differentiable (by norm_num) x).hasFDerivAt
  have hconst : HasFDerivAt (fun _ : Ambient 2 => z) (0 : Ambient 2 →L[ℝ] ℝ) x :=
    hasFDerivAt_const z x
  have hh : fderiv ℝ (fun y => field y z) x =
      0 + (cutoff x • (d₂-0) + (scaledG x z-z) • d₁) :=
    (hconst.add (hc.mul (hg.sub hconst))).fderiv
  rw [hh]
  simp [d₁,d₂,mul_comm]

/-- Exact implicit differentiation of the tapered root. The two numerator
terms are the weighted horizontal periodic derivative and the cutoff error. -/
theorem taperRoot_deriv_mul {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (hT : Continuous T) (x v : Ambient 2) :
    let z := taperRoot h x
    fieldVertical x z * fderiv ℝ (taperRoot h) x v =
      -(cutoff x*fderiv ℝ (fun y => scaledG y z) x v +
        fderiv ℝ cutoff x v*(scaledG x z-z)) := by
  let z := taperRoot h x
  let F (q : Ambient 2 × ℝ) := field q.1 q.2
  let L := fderiv ℝ F (x,z)
  let D := fderiv ℝ (taperRoot h) x
  have hF : HasFDerivAt F L (x,z) :=
    (field_contDiff.differentiable (by norm_num) (x,z)).hasFDerivAt
  have hr : HasFDerivAt (taperRoot h) D x :=
    ((taperRoot_contDiff h hT).differentiable (by norm_num) x).hasFDerivAt
  have hc := hF.comp x ((hasFDerivAt_id x).prodMk hr)
  have he : F ∘ (fun y => (id y,taperRoot h y)) = fun _ => 0 :=
    funext fun y => (taperRoot_spec h y).2
  have hsum : L (v,D v) = 0 := by
    have hj := hc.fderiv
    rw [he, fderiv_const_apply] at hj
    exact congrArg (fun M : Ambient 2 →L[ℝ] ℝ => M v) hj.symm
  have hline : HasFDerivAt (fun y : Ambient 2 => (y,z))
      (ContinuousLinearMap.inl ℝ (Ambient 2) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  have hFp : HasFDerivAt (F ∘ (fun y : Ambient 2 => (y,z)))
      (L ∘L ContinuousLinearMap.inl ℝ (Ambient 2) ℝ) x := hF.comp x hline
  have hh : L (v,0) = fderiv ℝ (fun y => field y z) x v :=
    congrArg (fun M : Ambient 2 →L[ℝ] ℝ => M v) hFp.fderiv.symm
  have hv : L (0,D v) = fieldVertical x z * D v := horizontalVertical_apply x z (D v)
  have hsplit : L (v,D v) = L (v,0) + L (0,D v) := by
    rw [← L.map_add]
    simp
  rw [hsplit, hh, hv, field_horizontal_deriv] at hsum
  change fieldVertical x z * D v = _
  linarith only [hsum]

theorem fieldVertical_lower (x : Ambient 2) (z : ℝ) {d : ℝ}
    (hd : d ≤ Periodic.vertical (scaledPhase x) (z/epsilon+2)) :
    min 1 d ≤ fieldVertical x z := by
  have hc := cutoff_bounds x
  calc
    min 1 d = (1-cutoff x)*min 1 d + cutoff x*min 1 d := by ring
    _ ≤ (1-cutoff x)*1 + cutoff x*Periodic.vertical (scaledPhase x) (z/epsilon+2) :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hc.2))
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd) hc.1)
    _ = fieldVertical x z := by rw [mul_one, fieldVertical]

/-- A scaled periodic horizontal-to-vertical derivative ratio and separate
cutoff and field-error bounds imply a slope bound for the actual tapered graph. -/
theorem taperRoot_fderiv_bound {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (hT : Continuous T) (x : Ambient 2) {L C A d : ℝ} (hL : 0 ≤ L) (hd : 0 < d)
    (hden : d ≤ fieldVertical x (taperRoot h x))
    (hcut : ‖fderiv ℝ cutoff x‖ ≤ C)
    (herr : |scaledG x (taperRoot h x)-taperRoot h x| ≤ A)
    (hratio : ∀ v : Ambient 2,
      |fderiv ℝ (fun y => scaledG y (taperRoot h x)) x v| ≤
        L*Periodic.vertical (scaledPhase x) (taperRoot h x/epsilon+2)*‖v‖) :
    ‖fderiv ℝ (taperRoot h) x‖ ≤ L+C*A/d := by
  let z := taperRoot h x
  let den := fieldVertical x z
  let pz := Periodic.vertical (scaledPhase x) (z/epsilon+2)
  have hC : 0 ≤ C := (norm_nonneg _).trans hcut
  have hA : 0 ≤ A := (abs_nonneg _).trans herr
  have hdenPos : 0 < den := hd.trans_le hden
  have hCA : 0 ≤ C*A/d := div_nonneg (mul_nonneg hC hA) hd.le
  have hcut₀ := cutoff_bounds x
  have huv : cutoff x*pz ≤ den := by
    unfold den fieldVertical pz
    linarith only [hcut₀.2]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hL hCA)
  intro v
  rw [Real.norm_eq_abs]
  have hprod := congrArg abs (taperRoot_deriv_mul h hT x v)
  rw [abs_mul, abs_of_pos hdenPos, abs_neg] at hprod
  apply (mul_le_mul_iff_right₀ hdenPos).mp
  rw [hprod]
  have hX : |fderiv ℝ cutoff x v| ≤ C*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ cutoff x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hcut (norm_nonneg v))
  have hV : C*A ≤ den*(C*A/d) := by
    calc
      C*A = (C*A/d)*d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ (C*A/d)*den := mul_le_mul_of_nonneg_left hden hCA
      _ = den*(C*A/d) := mul_comm _ _
  calc
    _ ≤ cutoff x*|fderiv ℝ (fun y => scaledG y z) x v| +
        |fderiv ℝ cutoff x v| * |scaledG x z-z| := by
      simpa only [abs_mul, abs_of_nonneg hcut₀.1] using abs_add_le
        (cutoff x*fderiv ℝ (fun y => scaledG y z) x v)
        (fderiv ℝ cutoff x v*(scaledG x z-z))
    _ ≤ cutoff x*(L*pz*‖v‖) + (C*‖v‖)*A :=
      add_le_add (mul_le_mul_of_nonneg_left (hratio v) hcut₀.1)
        (mul_le_mul hX herr (abs_nonneg _) (mul_nonneg hC (norm_nonneg _)))
    _ = (L*(cutoff x*pz)+C*A)*‖v‖ := by ring
    _ ≤ (L*den+den*(C*A/d))*‖v‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left huv hL) hV) (norm_nonneg _)
    _ = _ := by ring

theorem taperRoot_slope_of_periodic_bounds {T : Periodic.Phase → ℝ}
    (h : PeriodicGraphData T) (hT : Continuous T) (x : Ambient 2)
    (hvert : (1/8:ℝ) ≤ Periodic.vertical (scaledPhase x) (taperRoot h x/epsilon+2))
    (hratio : ∀ v : Ambient 2,
      |fderiv ℝ (fun y => scaledG y (taperRoot h x)) x v| ≤
        (79/100:ℝ)*Periodic.vertical (scaledPhase x) (taperRoot h x/epsilon+2)*‖v‖) :
    ‖fderiv ℝ (taperRoot h) x‖ ≤ (4/5:ℝ) := by
  have hden : (1/8:ℝ) ≤ fieldVertical x (taperRoot h x) := by
    simpa only [min_eq_right (by norm_num : (1/8:ℝ) ≤ 1)] using
      fieldVertical_lower x _ hvert
  have H := taperRoot_fderiv_bound h hT x (by norm_num : 0 ≤ (79/100:ℝ))
    (by norm_num : 0 < (1/8:ℝ)) hden (cutoff_fderiv_bound x)
    (scaledG_sub_height_bound x (taperRoot_depth h x).1) hratio
  apply H.trans
  norm_num [epsilon, width, Certificate.eps, Certificate.w]

theorem field_pos_above {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    {x : Ambient 2} {z : ℝ} (hz : taperRoot h x < z) : 0 < field x z := by
  by_cases hz₀ : z ≤ 0
  · have hroot := taperRoot_spec h x
    have hmono := field_mono h x hroot.1
      ⟨hroot.1.1.trans hz.le, hz₀⟩ hz
    rwa [hroot.2] at hmono
  · have hz' : 0 < z := lt_of_not_ge hz₀
    have hp : 2 ≤ z/epsilon+2 := by
      linarith only [div_nonneg hz'.le epsilon_pos.le]
    have hg : 0 < scaledG x z := by
      rw [scaledG_eq]
      exact mul_pos epsilon_pos (periodicG_pos_of_two_le _ hp)
    have hc := cutoff_bounds x
    have hMin : 0 < min z (scaledG x z) := lt_min hz' hg
    apply hMin.trans_le
    calc
      min z (scaledG x z) =
          (1-cutoff x)*min z (scaledG x z) + cutoff x*min z (scaledG x z) := by ring
      _ ≤ (1-cutoff x)*z + cutoff x*scaledG x z :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hc.2))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.1)
      _ = field x z := by unfold field; ring

/-- The selected zero is the top zero of the actual tapered Fourier potential
on the entire vertical line. -/
theorem taperRoot_isGreatest {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    IsGreatest {z | field x z = 0} (taperRoot h x) := by
  refine ⟨(taperRoot_spec h x).2, ?_⟩
  intro z hz
  have hz' : field x z = 0 := hz
  exact le_of_not_gt fun ht => (field_pos_above h ht).ne' hz'

/-- The R42 rounded cap associated with the certified periodic graph. -/
noncomputable def profile {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) :
    PhysicalStage.CapProfile :=
  RoundedGenerator.roundedProfile (taperRoot h) (fun x => (taperRoot_depth h x).2)
    (taperRoot_off_core h)

theorem profile_height_node {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T)
    (i : RoundedGenerator.NodeIndex) :
    (profile h).height (RoundedGenerator.node i) =
      (PhysicalStage.r42RationalHeight (taperRoot h (RoundedGenerator.node i)) : ℝ) :=
  RoundedGenerator.roundedProfile_height_node _ _ _ i

/-- The plane-to-graph depth bound persists under upward rounding and
affine interpolation. -/
theorem profile_height_depth {T : Periodic.Phase → ℝ} (h : PeriodicGraphData T) (x : Ambient 2) :
    (profile h).height x ∈ Icc (-2*epsilon) 0 := by
  refine ⟨?_,(profile h).height_nonpos x⟩
  let H := RoundedGenerator.roundedNodeHeight (taperRoot h)
  have hn : ∀ y, taperRoot h y ≤ 0 := fun y => (taperRoot_depth h y).2
  have hs := taperRoot_off_core h
  have hD (i : RoundedGenerator.NodeIndex) : -2*epsilon ≤ H i :=
    (taperRoot_depth h (RoundedGenerator.node i)).1.trans
      (RoundedGenerator.roundedNodeHeight_bounds (taperRoot h) i (hn _)).1
  by_cases hx : x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
      x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1
  · have he : (profile h).height x = 0 :=
      RoundedGenerator.roundedProfile_height_outer _ hn hs _ hx
    rw [he]
    linarith only [epsilon_pos]
  · push Not at hx
    obtain ⟨⟨i,j,b⟩, hmem⟩ := RoundedGenerator.exists_triangleCell x
      ⟨hx.1.le, hx.2.1.le⟩ ⟨hx.2.2.1.le,hx.2.2.2.le⟩
    have he : (profile h).height x = RoundedGenerator.triangleHeight H (i,j,b) x :=
      RoundedGenerator.roundedProfile_height_triangle _ hn hs hmem
    let D (k : RoundedGenerator.NodeIndex) := -2*epsilon-H k
    have hgap : RoundedGenerator.triangleHeight D (i,j,b) x ≤ 0 :=
      RoundedGenerator.triangleHeight_nonpos (fun k => sub_nonpos.mpr (hD k)) hmem
    have hid : RoundedGenerator.triangleHeight D (i,j,b) x =
        -2*epsilon-RoundedGenerator.triangleHeight H (i,j,b) x := by
      cases b
      · simp only [RoundedGenerator.triangleHeight_upper,D]
        ring
      · simp only [RoundedGenerator.triangleHeight_lower,D]
        ring
    rw [hid, ← he] at hgap
    exact sub_nonpos.mp hgap


end ABG4.TaperedGenerator
