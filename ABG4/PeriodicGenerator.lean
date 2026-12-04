module

public import ABG4.Quadrature
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

namespace ABG4.Periodic
open Finset InnerProductSpace Real Set
open scoped Topology Laplacian ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Phase := ℝ × ℝ

/-- Squared length of a triangular reciprocal lattice vector. -/
def shellIndex (k : ℤ × ℤ) : ℤ := k.1^2 + k.2^2 - k.1*k.2

noncomputable def waveX (k : ℤ × ℤ) : ℝ := k.1 - (k.2 : ℝ)/2
noncomputable def waveY (k : ℤ × ℤ) : ℝ := √(3:ℝ) * k.2 / 2

theorem wave_norm_sq (k : ℤ × ℤ) :
    waveX k ^ 2 + waveY k ^ 2 = (shellIndex k : ℝ) := by
  simp only [waveX, waveY, shellIndex, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul]
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (k.2 : ℝ)^2/4 * hs

/-- The exact order-independent spectrum and signed numerators of certificates/seed.json. -/
def shells : Finset ℕ := {1, 3, 4, 7, 9, 12, 13, 16, 19, 21}

def numerator : ℕ → ℤ
  | 1 => 19787344
  | 3 => -9381309
  | 4 => -5847249
  | 7 => 8671814
  | 12 => -1633475
  | 13 => -2246900
  | 19 => 534629
  | 21 => 524175
  | _ => 0

/-- One representative of each opposite pair. A square of radius five already
contains every vector in these shells. -/
def modes (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 0 5).product (Finset.Icc (-5) 5)).filter fun k =>
    (0 < k.1 ∨ k.1 = 0 ∧ 0 < k.2) ∧ shellIndex k = m

theorem mem_modes {m : ℕ} (hm : m ≤ 21) (k : ℤ × ℤ) :
    k ∈ modes m ↔ (0 < k.1 ∨ k.1 = 0 ∧ 0 < k.2) ∧ shellIndex k = m := by
  rw [modes, mem_filter, and_iff_right_iff_imp]
  change _ → k ∈ ((Finset.Icc 0 5) ×ˢ (Finset.Icc (-5) 5))
  rw [mem_product, Finset.mem_Icc, Finset.mem_Icc]
  rintro ⟨h, hk⟩
  have hM : (m : ℤ) ≤ 21 := by exact_mod_cast hm
  have h1 : 3 * k.1^2 ≤ 84 := by
    nlinarith only [show k.1^2 + k.2^2 - k.1*k.2 = (m : ℤ) from hk,
      hM, sq_nonneg (k.1 - 2*k.2)]
  have h2 : 3 * k.2^2 ≤ 84 := by
    nlinarith only [show k.1^2 + k.2^2 - k.1*k.2 = (m : ℤ) from hk,
      hM, sq_nonneg (2*k.1 - k.2)]
  refine ⟨⟨by rcases h with h | h <;> omega, ?_⟩, ?_, ?_⟩
  · by_contra! hd
    have h6 : 6 ≤ k.1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ k.1-6 by omega) (show 0 ≤ k.1+6 by omega)]
  · by_contra! hd
    have h6 : k.2 ≤ -6 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -6-k.2 by omega) (show 0 ≤ 6-k.2 by omega)]
  · by_contra! hd
    have h6 : 6 ≤ k.2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ k.2-6 by omega) (show 0 ≤ k.2+6 by omega)]

theorem modes_card :
    (List.map (fun m => (modes m).card) [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]) =
      [3, 3, 3, 6, 3, 3, 6, 3, 6, 6] := by decide

noncomputable def phaseMode (k : ℤ × ℤ) (m : ℕ) (p : Phase) (z : ℝ) : ℝ :=
  Real.exp (-√(m:ℝ)*z) * Real.cos ((k.1 : ℝ)*p.1 + (k.2 : ℝ)*p.2)

noncomputable def physicalMode (k : ℤ × ℤ) (m : ℕ) (x : Space) : ℝ :=
  Real.exp (-√(m:ℝ)*x 2) * Real.cos (waveX k*x 0 + waveY k*x 1)

/-- Per-mode weight after averaging the representatives within a shell. -/
noncomputable def weight (m : ℕ) : ℝ :=
  ((numerator m : ℝ) / 10000000) / (modes m).card

/-- The R42 potential in the phase coordinates used by directed quadrature. -/
noncomputable def G (p : Phase) (z : ℝ) : ℝ :=
  z - 523/500 + ∑ m ∈ shells, ∑ k ∈ modes m, weight m * phaseMode k m p z

/-- The same potential in an orthonormal Euclidean coordinate system. -/
noncomputable def physicalG (x : Space) : ℝ :=
  x 2 - 523/500 + ∑ m ∈ shells, ∑ k ∈ modes m, weight m * physicalMode k m x

noncomputable def phase (x : Space) : Phase := (x 0, -x 0/2 + √(3:ℝ)*x 1/2)

theorem physicalG_eq (x : Space) : physicalG x = G (phase x) (x 2) := by
  unfold physicalG G
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  simp only [physicalMode, phaseMode, phase, waveX, waveY]
  congr 3
  ring

private theorem physicalMode_smooth (k : ℤ × ℤ) (m : ℕ) :
    ContDiff ℝ 2 (physicalMode k m) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun x : Space => x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
  unfold physicalMode
  fun_prop

private theorem affineLine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b*s) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-- An ordinary line derivative computes the diagonal value of the Hessian. -/
private theorem line_second {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (x v : Space) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v,v] := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have Gd : ContDiff ℝ 2 (fun y => f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv 2 ((fun y => f (x+y)) ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right Gd 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero, iteratedFDeriv_comp_add_left, add_zero]
  congr 1
  ext i
  fin_cases i <;> simp [L]

private theorem exp_cos_second (a b c d : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (a+b*t)*Real.cos (c+d*t)) 0 =
      Real.exp a * ((b^2-d^2)*Real.cos c - 2*b*d*Real.sin c) := by
  have expD (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.exp (a+b*s)) (Real.exp (a+b*t)*b) t :=
    (affineLine_deriv a b t).exp
  have cosD (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.cos (c+d*s)) (-Real.sin (c+d*t)*d) t :=
    (affineLine_deriv c d t).cos
  have sinD (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.sin (c+d*s)) (Real.cos (c+d*t)*d) t :=
    (affineLine_deriv c d t).sin
  have hd (t : ℝ) :
      deriv (fun s : ℝ => Real.exp (a+b*s)*Real.cos (c+d*s)) t =
        b*(Real.exp (a+b*t)*Real.cos (c+d*t)) -
          d*(Real.exp (a+b*t)*Real.sin (c+d*t)) := by
    erw [((expD t).mul (cosD t)).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv _ =
    fun t => b*(Real.exp (a+b*t)*Real.cos (c+d*t)) -
        d*(Real.exp (a+b*t)*Real.sin (c+d*t)) from funext hd]
  erw [((((expD 0).mul (cosD 0)).const_mul b).sub
    (((expD 0).mul (sinD 0)).const_mul d)).deriv]
  simp only [mul_zero, add_zero]
  ring

private theorem mode_diagonal (k : ℤ × ℤ) (m : ℕ) (x v : Space) :
    iteratedFDeriv ℝ 2 (physicalMode k m) x ![v,v] =
      let a := -√(m:ℝ)*x 2
      let b := -√(m:ℝ)*v 2
      let c := waveX k*x 0 + waveY k*x 1
      let d := waveX k*v 0 + waveY k*v 1
      Real.exp a * ((b^2-d^2)*Real.cos c - 2*b*d*Real.sin c) := by
  rw [← line_second (physicalMode_smooth k m)]
  have h : (fun t : ℝ => physicalMode k m (x+t • v)) =
      fun t => Real.exp (-√(m:ℝ)*x 2 + (-√(m:ℝ)*v 2)*t) *
        Real.cos ((waveX k*x 0+waveY k*x 1) + (waveX k*v 0+waveY k*v 1)*t) := by
    funext t
    simp only [physicalMode, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 2 <;> ring
  rw [h]
  apply exp_cos_second

/-- Each reciprocal wave solves the Euclidean Laplace equation on all of ℝ³. -/
theorem physicalMode_laplacian {k : ℤ × ℤ} {m : ℕ} (hk : shellIndex k = m) :
    Δ (physicalMode k m) = 0 := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three, EuclideanSpace.basisFun_apply, mode_diagonal,
    Pi.zero_apply]
  norm_num
  have hw := wave_norm_sq k
  rw [hk, Int.cast_natCast] at hw
  linear_combination
    -(Real.cos (waveX k*x 0+waveY k*x 1)*Real.exp (-(√(m:ℝ)*x 2))) * hw

theorem physicalMode_harmonic {k : ℤ × ℤ} {m : ℕ} (hk : shellIndex k = m) :
    HarmonicOnNhd (physicalMode k m) univ := by
  intro x _
  exact ⟨(physicalMode_smooth k m).contDiffAt, by rw [physicalMode_laplacian hk]⟩

private theorem harmonic_sum {ι : Type*} (s : Finset ι) (f : ι → Space → ℝ)
    (h : ∀ i ∈ s, HarmonicOnNhd (f i) univ) :
    HarmonicOnNhd (fun x => ∑ i ∈ s, f i x) univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem height_harmonic : HarmonicOnNhd (fun x : Space => x 2) univ := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2
  intro x _
  refine ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun y => ?_⟩
  change (Δ (L : Space → ℝ)) y = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hL : fderiv ℝ (L : Space → ℝ) = fun _ => L := funext fun _ => L.fderiv
  simp [iteratedFDeriv_two_apply, hL]

/-- The finite R42 sum, including its affine height term, is harmonic. -/
theorem physicalG_harmonic : HarmonicOnNhd physicalG univ := by
  apply (height_harmonic.sub (harmonicOnNhd_const _)).add
  refine harmonic_sum shells _ fun m hm => harmonic_sum (modes m) _ fun k hk => ?_
  have h : shellIndex k = (m : ℤ) := (Finset.mem_filter.mp hk).2.2
  exact (physicalMode_harmonic h).const_smul

theorem G_smooth {n : ℕ∞ω} : ContDiff ℝ n (fun w : Phase × ℝ => G w.1 w.2) := by
  unfold G
  apply ContDiff.add (by fun_prop)
  apply ContDiff.sum
  intro m _
  apply ContDiff.sum
  intro k _
  unfold phaseMode
  fun_prop

/-- Integer shifts in each phase coordinate preserve the actual potential. -/
theorem G_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    G (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) z = G p z := by
  unfold G
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  simp only [phaseMode]
  have h :
      (k.1 : ℝ)*(p.1 + (i : ℝ)*(2*π)) + (k.2 : ℝ)*(p.2 + (j : ℝ)*(2*π)) =
        (k.1 : ℝ)*p.1 + (k.2 : ℝ)*p.2 + (↑(k.1*i + k.2*j) : ℝ)*(2*π) := by
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

/-- Actual directional derivative of the phase pullback in direction v. -/
noncomputable def directional (v : Phase × ℝ) (p : Phase) (z : ℝ) : ℝ :=
  fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (p,z) v

noncomputable def vertical : Phase → ℝ → ℝ := directional ((0,0),1)
noncomputable def phaseU : Phase → ℝ → ℝ := directional ((1,0),0)
noncomputable def phaseV : Phase → ℝ → ℝ := directional ((0,1),0)

theorem partial_smooth (v : Phase × ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun w : Phase × ℝ => directional v w.1 w.2) := by
  have h := (G_smooth (n := n+1)).fderiv_right (m := n) le_rfl
  exact h.clm_apply contDiff_const

theorem vertical_deriv (p : Phase) (z : ℝ) :
    HasDerivAt (G p) (vertical p z) z := by
  have hLine : HasDerivAt (fun t : ℝ => (p,t)) ((0,0),1) z := by
    exact (hasDerivAt_const z p).prodMk (hasDerivAt_id z)
  exact (G_smooth.differentiable (n := 1) (by norm_num)
    (p,z)).hasFDerivAt.comp_hasDerivAt z hLine

private theorem vertical_invertible {p : Phase} {z : ℝ} (hp : vertical p z ≠ 0) :
    (fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (p,z) ∘L
      ContinuousLinearMap.inr ℝ Phase ℝ).IsInvertible := by
  let L := fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (p,z) ∘L
    ContinuousLinearMap.inr ℝ Phase ℝ
  have hL (r : ℝ) : L r = vertical p z * r := by
    calc
      L r = L (r • (1:ℝ)) := by simp
      _ = r • L 1 := L.map_smul r 1
      _ = vertical p z * r := by change r * vertical p z = _; ring
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (vertical p z)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro a
    change L ((vertical p z)⁻¹ * a) = a
    rw [hL, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  · apply ContinuousLinearMap.ext
    intro a
    change (vertical p z)⁻¹ * L a = a
    rw [hL, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-- Enclosures refer to the real functions evaluated by the interval engine.
The signs and vertical derivative bound select one simple root in the slab. -/
structure Slab (cell : Set Phase) (lo hi d : ℝ) : Prop where
  width : lo < hi
  slope_pos : 0 < d
  lower : ∀ p ∈ cell, G p lo < 0
  upper : ∀ p ∈ cell, 0 < G p hi
  slope : ∀ p ∈ cell, ∀ z ∈ Icc lo hi, d ≤ vertical p z

private theorem vertical_slope {p : Phase} {l r d : ℝ}
    (slope : ∀ z ∈ Icc l r, d ≤ vertical p z) :
    ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≤ y → d*(y-x) ≤ G p y-G p x := by
  have hdiff : Differentiable ℝ (G p) := fun z => (vertical_deriv p z).differentiableAt
  apply (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
    hdiff.differentiableOn
  intro z hz
  rw [(vertical_deriv p z).deriv]
  exact slope z (interior_subset hz)

/-- Translate the engine's centered value and positive slope enclosures
into strict bracket signs at the two endpoints. -/
theorem slab_of_residual {cell : Set Phase} {lo hi d z₀ e : ℝ}
    (hl : lo < z₀) (hr : z₀ < hi) (hd : 0 < d)
    (hres : ∀ p ∈ cell, |G p z₀| ≤ e)
    (hL : e < d*(z₀-lo)) (hR : e < d*(hi-z₀))
    (hs : ∀ p ∈ cell, ∀ z ∈ Icc lo hi, d ≤ vertical p z) :
    Slab cell lo hi d := by
  refine ⟨hl.trans hr, hd, ?_, ?_, hs⟩
  · intro p hp
    have H := vertical_slope (hs p hp) lo ⟨le_rfl, (hl.trans hr).le⟩ z₀ ⟨hl.le, hr.le⟩ hl.le
    have E := (abs_le.mp (hres p hp)).2
    linarith
  · intro p hp
    have H := vertical_slope (hs p hp) z₀ ⟨hl.le, hr.le⟩ hi ⟨(hl.trans hr).le, le_rfl⟩ hr.le
    have E := (abs_le.mp (hres p hp)).1
    linarith

theorem Slab.mono {cell : Set Phase} {lo hi d : ℝ} (s : Slab cell lo hi d)
    {p : Phase} (hp : p ∈ cell) : StrictMonoOn (G p) (Icc lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun z _ => (vertical_deriv p z).continuousAt.continuousWithinAt)
  intro z hz
  rw [(vertical_deriv p z).deriv]
  exact s.slope_pos.trans_le (s.slope p hp z (interior_subset hz))

theorem Slab.exists_root {cell : Set Phase} {lo hi d : ℝ} (s : Slab cell lo hi d)
    {p : Phase} (hp : p ∈ cell) : ∃ z ∈ Ioo lo hi, G p z = 0 := by
  have hcont : Continuous (G p) := continuous_iff_continuousAt.mpr fun z =>
    (vertical_deriv p z).continuousAt
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc s.width.le hcont.continuousOn
    (show 0 ∈ Icc (G p lo) (G p hi) from ⟨(s.lower p hp).le, (s.upper p hp).le⟩)
  exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by intro h; rw [← h] at hzero; linarith [s.lower p hp]),
    lt_of_le_of_ne hz.2 (by intro h; rw [h] at hzero; linarith [s.upper p hp])⟩, hzero⟩

/-- Two slabs with a common certified height agree on the root at a common
phase point. This also handles a shared edge between translated period cells. -/
theorem Slab.agree {s t : Set Phase} {a b c d A B : ℝ}
    (S : Slab s a b A) (T : Slab t c d B) {p : Phase} (hp : p ∈ s) (hq : p ∈ t)
    (overlap : (Icc a b ∩ Icc c d).Nonempty)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (hx₀ : G p x = 0) (hy₀ : G p y = 0) : x = y := by
  obtain ⟨z,hz,hz'⟩ := overlap
  have M := S.mono hp
  have N := T.mono hq
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · have hpz : 0 < G p z := hx₀ ▸ M hx hz hxz
    have hyz : y < z := by
      by_contra! h
      have := N.monotoneOn hz' hy h
      linarith
    have hyS : y ∈ Icc a b := ⟨by
      by_contra! ha
      have := N.monotoneOn hy ⟨hy.1.trans ha.le, hz.1.trans hz'.2⟩ ha.le
      linarith [S.lower p hp], hyz.le.trans hz.2⟩
    exact M.injOn hx hyS (hx₀.trans hy₀.symm)
  · exact N.injOn hz' hy (hx₀.trans hy₀.symm)
  · have hnz : G p z < 0 := hx₀ ▸ M hz hx hzx
    have hzy : z < y := by
      by_contra! h
      have := N.monotoneOn hy hz' h
      linarith
    have hyS : y ∈ Icc a b := ⟨hz.1.trans hzy.le, by
      by_contra! hb
      have := N.monotoneOn ⟨hz'.1.trans hz.2, hb.le.trans hy.2⟩ hy hb.le
      linarith [S.upper p hp]⟩
    exact M.injOn hx hyS (hx₀.trans hy₀.symm)

private theorem Slab.continuousOn_root {cell : Set Phase} {lo hi d : ℝ}
    (s : Slab cell lo hi d) {T : Phase → ℝ}
    (hT : ∀ p ∈ cell, T p ∈ Ioo lo hi ∧ G p (T p) = 0) :
    ContinuousOn T cell := by
  intro p hp
  have hpd := s.slope_pos.trans_le (s.slope p hp (T p) (Ioo_subset_Icc_self (hT p hp).1))
  have hd : ContDiffAt ℝ 2 (fun w : Phase × ℝ => G w.1 w.2) (p,T p) := G_smooth.contDiffAt
  let hne : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let hi₂ := vertical_invertible hpd.ne'
  let Z := hd.implicitFunction hne hi₂
  have hZp : Z p = T p := hd.implicitFunction_apply_self hne hi₂
  have hCZ : ContinuousAt Z p := (hd.contDiffAt_implicitFunction hne hi₂).continuousAt
  have hNb : Ioo lo hi ∈ nhds (Z p) := by
    rw [hZp]
    exact Ioo_mem_nhds (hT p hp).1.1 (hT p hp).1.2
  have hZI := hCZ.eventually_mem hNb
  have hZ0 : ∀ᶠ q in nhds p, G q (Z q) = 0 := by
    simpa only [Z, (hT p hp).2] using hd.eventually_apply_implicitFunction hne hi₂
  apply hCZ.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [hZI.filter_mono nhdsWithin_le_nhds, hZ0.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := cell) (a := p)] with q hqI hq0 hq
    exact (s.mono hq).injOn (Ioo_subset_Icc_self (hT q hq).1) (Ioo_subset_Icc_self hqI)
      ((hT q hq).2.trans hq0.symm)
  · exact hZp.symm

/-- Adjacent-cell overlap suffices if cells containing a given phase point can
be joined there. This includes the chain through the edges at a grid vertex. -/
theorem smooth_graph_of_slabs {ι : Type*} (cell : ι → Set Phase)
    (lo hi d : ι → ℝ)
    (slab : ∀ i, Slab (cell i) (lo i) (hi i) (d i))
    (cover : ⋃ i, cell i = univ) (hclosed : ∀ i, IsClosed (cell i))
    (lf : LocallyFinite cell)
    (chains : ∀ p i j, p ∈ cell i → p ∈ cell j →
      Relation.ReflTransGen
        (fun i j => p ∈ cell i ∧ p ∈ cell j ∧
          (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Nonempty) i j) :
    ∃ T : Phase → ℝ, ContDiff ℝ 2 T ∧
      ∀ i p, p ∈ cell i →
        T p ∈ Ioo (lo i) (hi i) ∧ G p (T p) = 0 ∧ d i ≤ vertical p (T p) := by
  classical
  have hc (p : Phase) : ∃ i, p ∈ cell i := by
    apply mem_iUnion.mp
    rw [cover]
    exact mem_univ p
  let index (p : Phase) := (hc p).choose
  have hindex (p : Phase) : p ∈ cell (index p) := (hc p).choose_spec
  let root (p : Phase) (i : ι) (hp : p ∈ cell i) := ((slab i).exists_root hp).choose
  have hroot (p : Phase) (i : ι) (hp : p ∈ cell i) :
      root p i hp ∈ Ioo (lo i) (hi i) ∧ G p (root p i hp) = 0 :=
    ((slab i).exists_root hp).choose_spec
  let T (p : Phase) := root p (index p) (hindex p)
  have hT (i : ι) (p : Phase) (hp : p ∈ cell i) :
      T p ∈ Ioo (lo i) (hi i) ∧ G p (T p) = 0 := by
    have go {j : ι} (c : Relation.ReflTransGen
        (fun i j => p ∈ cell i ∧ p ∈ cell j ∧
          (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Nonempty) (index p) j) :
        ∀ hj : p ∈ cell j, T p = root p j hj := by
      induction c with
      | refl => intro; rfl
      | tail _ edge ih =>
        intro _
        refine (ih edge.1).trans ((slab _).agree (slab _) edge.1 edge.2.1 edge.2.2
          (Ioo_subset_Icc_self (hroot p _ edge.1).1)
          (Ioo_subset_Icc_self (hroot p _ edge.2.1).1)
          (hroot p _ edge.1).2 (hroot p _ edge.2.1).2)
    rw [go (chains p (index p) i (hindex p) hp) hp]
    exact hroot p i hp
  have cT : Continuous T :=
    lf.continuous cover hclosed fun i => (slab i).continuousOn_root (hT i)
  refine ⟨T, contDiff_iff_contDiffAt.mpr ?_, fun i p hp =>
    ⟨(hT i p hp).1, (hT i p hp).2, (slab i).slope p hp _ (Ioo_subset_Icc_self (hT i p hp).1)⟩⟩
  intro p
  have hzero (q : Phase) : G q (T q) = 0 := (hT (index q) q (hindex q)).2
  have hpz := (slab (index p)).slope_pos.trans_le
    ((slab (index p)).slope p (hindex p) (T p) (Ioo_subset_Icc_self (hT _ _ (hindex p)).1))
  have hd : ContDiffAt ℝ 2 (fun w : Phase × ℝ => G w.1 w.2) (p,T p) := G_smooth.contDiffAt
  let hne : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let hi₂ := vertical_invertible hpz.ne'
  have H := hd.eventually_apply_eq_iff_implicitFunction hne hi₂
  have ht : Filter.Tendsto (fun q => (q,T q)) (nhds p) (nhds (p,T p)) :=
    continuousAt_id.prodMk cT.continuousAt
  apply (hd.contDiffAt_implicitFunction hne hi₂).congr_of_eventuallyEq
  filter_upwards [ht.eventually H] with q hq
  exact (hq.mp ((hzero q).trans (hzero p).symm)).symm

/-- The Euclidean squared gradient expressed in reciprocal phase coordinates. -/
noncomputable def Q (p : Phase) (z : ℝ) : ℝ :=
  vertical p z ^ 2 + (phaseU p z - phaseV p z/2)^2 + (3/4)*phaseV p z^2

/-- The compensated entropy density at the selected zero of the potential. -/
noncomputable def H (T : Phase → ℝ) (p : Phase) : ℝ :=
  let q := Q p (T p)
  (q*Real.log q/vertical p (T p)-q+1)/2

theorem Q_pos {p : Phase} {z : ℝ} (h : 0 < vertical p z) : 0 < Q p z := by
  unfold Q
  positivity

theorem H_smooth {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hpos : ∀ p, 0 < vertical p (T p)) : ContDiff ℝ 2 (H T) := by
  have hG : ContDiff ℝ 2 (fun p => (p,T p)) := contDiff_id.prodMk hT
  have hp : ContDiff ℝ 2 (fun p => vertical p (T p)) :=
    (partial_smooth ((0,0),1)).comp hG
  have hu : ContDiff ℝ 2 (fun p => phaseU p (T p)) :=
    (partial_smooth ((1,0),0)).comp hG
  have hv : ContDiff ℝ 2 (fun p => phaseV p (T p)) :=
    (partial_smooth ((0,1),0)).comp hG
  have hq : ContDiff ℝ 2 (fun p => Q p (T p)) := by
    unfold Q
    fun_prop
  have hl := hq.log (fun p => (Q_pos (hpos p)).ne')
  apply ContDiff.div _ contDiff_const (fun _ => two_ne_zero)
  exact (((hq.mul hl).div hp (fun p => (hpos p).ne')).sub hq).add contDiff_const

open MeasureTheory intervalIntegral
open scoped Interval

/-- Recenter a square cell at its phase midpoint. The first argument is the
outer integration variable, as in square_midpoint_upper. -/
noncomputable def centeredDensity (T : Phase → ℝ) (p : Phase) (y x : ℝ) : ℝ :=
  H T (p.1+x,p.2+y)

noncomputable def cellAverage (T : Phase → ℝ) (a : ℝ) (p : Phase) : ℝ :=
  (∫ y in (-a)..a, (∫ x in (-a)..a, centeredDensity T p y x)/(2*a))/(2*a)

/-- A numerical cell jet needs to bound the actual second derivatives of H
along the selected zero graph. -/
theorem cellAverage_upper {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hpos : ∀ p, 0 < vertical p (T p)) {a Mx My : ℝ} (ha : 0 < a) (p : Phase)
    (hxx : ∀ y ∈ Icc (-a) a, ∀ x ∈ Icc (-a) a,
      iteratedDeriv 2 (centeredDensity T p y) x ≤ Mx)
    (hyy : ∀ y ∈ Icc (-a) a, iteratedDeriv 2 (fun u => centeredDensity T p u 0) y ≤ My) :
    cellAverage T a p ≤ H T p + (Mx+My)*a^2/6 := by
  have hH := H_smooth hT hpos
  have smoothX (y : ℝ) : ContDiff ℝ 2 (centeredDensity T p y) :=
    hH.comp (by fun_prop : ContDiff ℝ 2 (fun x => (p.1+x,p.2+y)))
  have smoothY : ContDiff ℝ 2 (fun y => centeredDensity T p y 0) :=
    hH.comp (by fun_prop : ContDiff ℝ 2 (fun y => (p.1+0,p.2+y)))
  have hc : Continuous (fun y => ∫ x in (-a)..a, centeredDensity T p y x) := by
    have hcont : Continuous (fun w : ℝ × ℝ => centeredDensity T p w.1 w.2) :=
      hH.continuous.comp (by fun_prop : Continuous (fun w : ℝ × ℝ => (p.1+w.2,p.2+w.1)))
    simpa only [intervalIntegral.integral_of_le (neg_le_self ha.le), integral_Icc_eq_integral_Ioc]
      using (continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
        (f := centeredDensity T p) hcont
        (isCompact_Icc (a := -a) (b := a)))
  have hi := (hc.div_const (2*a)).intervalIntegrable (μ := volume) (-a) a
  have bound := ABG4.square_midpoint_upper ha (centeredDensity T p) (fun y _ => smoothX y)
    hxx smoothY hyy hi
  simpa [cellAverage, centeredDensity] using bound

noncomputable def phaseCoordinates : Space →L[ℝ] Phase × ℝ :=
  let coord := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ)
  ((coord 0).prod ((-(1/2:ℝ)) • coord 0 + (√(3:ℝ)/2) • coord 1)).prod (coord 2)

private theorem phaseCoordinates_apply (x : Space) :
    phaseCoordinates x = (phase x, x 2) := by
  simp [phaseCoordinates, phase]
  ring

theorem physicalG_fderiv (x : Space) :
    fderiv ℝ physicalG x =
      fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (phase x,x 2) ∘L phaseCoordinates := by
  have hfun : physicalG = (fun w : Phase × ℝ => G w.1 w.2) ∘ phaseCoordinates := by
    funext x
    rw [Function.comp_apply, phaseCoordinates_apply, physicalG_eq]
  rw [hfun]
  have hd := (G_smooth (n := 1)).differentiable (by norm_num)
  simpa only [phaseCoordinates_apply] using
    ((hd (phaseCoordinates x)).hasFDerivAt.comp x phaseCoordinates.hasFDerivAt).fderiv

open scoped Gradient

/-- Q is the squared norm of the actual Euclidean gradient at the same point. -/
theorem Q_eq_physical_gradient (x : Space) :
    Q (phase x) (x 2) = ‖gradient physicalG x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  let L := fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (phase x,x 2)
  have hw (i : Fin 3) : gradient physicalG x i = L (phaseCoordinates (EuclideanSpace.single i 1)) := by
    have h := inner_gradient_left (f := physicalG) (x := x) (y := EuclideanSpace.single i 1)
    rw [physicalG_fderiv, ContinuousLinearMap.comp_apply] at h
    simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, L] using h
  have h0 : phaseCoordinates (EuclideanSpace.single (0 : Fin 3) 1) =
      (((1,0) : Phase),(0:ℝ)) - (1/2 : ℝ) • (((0,1) : Phase),(0:ℝ)) := by
    rw [phaseCoordinates_apply]
    norm_num [phase]
  have h1 : phaseCoordinates (EuclideanSpace.single (1 : Fin 3) 1) =
      (√(3:ℝ)/2) • (((0,1) : Phase),(0:ℝ)) := by
    rw [phaseCoordinates_apply]
    norm_num [phase]
  have h2 : phaseCoordinates (EuclideanSpace.single (2 : Fin 3) 1) =
      (((0,0) : Phase),(1:ℝ)) := by
    rw [phaseCoordinates_apply]
    norm_num [phase]
  rw [hw 0, hw 1, hw 2, h0, h1, h2, map_sub, map_smul, map_smul]
  simp only [Q, vertical, phaseU, phaseV, directional, smul_eq_mul]
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  change L _ ^ 2 + (L _ - L _/2)^2 + (3/4)*L _ ^ 2 = _
  linear_combination -(L (((0,1) : Phase),(0:ℝ)))^2/4 * hs

/-- The exact entry of the interval engine's vertical first jet. -/
theorem vertical_eq_sum (p : Phase) (z : ℝ) :
    vertical p z = 1 + ∑ m ∈ shells, ∑ k ∈ modes m,
      weight m * ((-√(m:ℝ)) * phaseMode k m p z) := by
  apply (vertical_deriv p z).unique
  unfold G
  apply ((hasDerivAt_id z).sub_const (523/500 : ℝ)).add
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun k _ => ?_
  have he : HasDerivAt (fun t : ℝ => Real.exp (-√(m:ℝ)*t))
      (Real.exp (-√(m:ℝ)*z)*(-√(m:ℝ))) z :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (-√(m:ℝ))).exp
  convert (he.mul_const (Real.cos ((k.1 : ℝ)*p.1+(k.2 : ℝ)*p.2))).const_mul (weight m)
    using 1 <;> simp [phaseMode, neg_mul, mul_left_comm, mul_comm, mul_assoc]

theorem vertical_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    vertical (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) z = vertical p z := by
  rw [← (vertical_deriv _ _).deriv, ← (vertical_deriv _ _).deriv]
  congr 1
  funext t
  exact G_translate p t i j

/-- A branch selected in the same certified slab at translated phase points
is periodic there. -/
theorem root_translate {T : Phase → ℝ} {cell : Set Phase} {lo hi d : ℝ}
    (slab : Slab cell lo hi d) {p : Phase} (hp : p ∈ cell) (i j : ℤ)
    (h0 : G p (T p) = 0) (hT : T p ∈ Icc lo hi)
    (h1 : G (p.1+(i : ℝ)*(2*π),p.2+(j : ℝ)*(2*π))
      (T (p.1+(i : ℝ)*(2*π),p.2+(j : ℝ)*(2*π))) = 0)
    (hT' : T (p.1+(i : ℝ)*(2*π),p.2+(j : ℝ)*(2*π)) ∈ Icc lo hi) :
    T (p.1+(i : ℝ)*(2*π),p.2+(j : ℝ)*(2*π)) = T p := by
  rw [G_translate] at h1
  exact (slab.mono hp).injOn hT' hT (h1.trans h0.symm)

noncomputable def halfWidth : ℝ := π/1024
noncomputable def gridCut (i : ℕ) : ℝ := i*(2*halfWidth)
noncomputable def gridCenter (i j : ℕ) : Phase := (gridCut j+halfWidth, gridCut i+halfWidth)

theorem halfWidth_pos : 0 < halfWidth := by unfold halfWidth; positivity

private theorem gridCut_zero : gridCut 0 = 0 := by simp [gridCut]
private theorem gridCut_end : gridCut 1024 = 2*π := by simp [gridCut, halfWidth]; ring
private theorem gridCut_next (i : ℕ) : gridCut (i+1) = gridCut i + 2*halfWidth := by
  push_cast [gridCut]
  ring

/-- The actual normalized projected mean over one fundamental phase square. -/
noncomputable def periodMean (T : Phase → ℝ) : ℝ :=
  (∫ y in 0..(2*π), ∫ x in 0..(2*π), H T (x,y))/(2*π)^2

private theorem continuous_parameter_integral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x in a..b, f y x) := by
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hf
      (isCompact_Icc (a := a) (b := b)))

private theorem integrateGrid {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i ∈ Finset.range 1024, ∫ x in gridCut i..gridCut (i+1), f x) =
      ∫ x in 0..(2*π), f x := by
  rw [← gridCut_zero, ← gridCut_end]
  exact intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => hf.intervalIntegrable _ _)

private theorem integrateGridSquare {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    (∑ i ∈ Finset.range 1024, ∑ j ∈ Finset.range 1024,
      ∫ y in gridCut i..gridCut (i+1), ∫ x in gridCut j..gridCut (j+1), F y x) =
        ∫ y in 0..(2*π), ∫ x in 0..(2*π), F y x := by
  let I (i : ℕ) (y : ℝ) := ∫ x in gridCut i..gridCut (i+1), F y x
  have hI (i : ℕ) : Continuous (I i) := by
    apply continuous_parameter_integral _ hF
    rw [gridCut_next]
    linarith [halfWidth_pos]
  have hx (y : ℝ) : Continuous (F y) := hF.comp (continuous_const.prodMk continuous_id)
  calc
    _ = ∑ j ∈ Finset.range 1024, ∑ i ∈ Finset.range 1024,
        ∫ y in gridCut i..gridCut (i+1), I j y := Finset.sum_comm
    _ = ∑ j ∈ Finset.range 1024, ∫ y in 0..(2*π), I j y :=
      Finset.sum_congr rfl fun j _ => integrateGrid (hI j)
    _ = ∫ y in 0..(2*π), ∑ j ∈ Finset.range 1024, I j y := by
      symm
      exact intervalIntegral.integral_finsetSum (fun j _ => (hI j).intervalIntegrable _ _)
    _ = _ := congrArg (fun h : ℝ → ℝ => ∫ y in 0..(2*π), h y)
      (funext fun y => integrateGrid (hx y))

private theorem cellAverage_recenter (T : Phase → ℝ) (i j : ℕ) :
    cellAverage T halfWidth (gridCenter i j) =
      (∫ y in gridCut i..gridCut (i+1), ∫ x in gridCut j..gridCut (j+1), H T (x,y)) /
        (2*halfWidth)^2 := by
  have cut_lower (k : ℕ) : gridCut k+halfWidth+(-halfWidth) = gridCut k := by ring
  have cut_upper (k : ℕ) : gridCut k+halfWidth+halfWidth = gridCut (k+1) := by
    rw [gridCut_next]
    ring
  have inner_eq (y : ℝ) :
      (∫ x in (-halfWidth)..halfWidth, centeredDensity T (gridCenter i j) y x) =
        ∫ x in gridCut j..gridCut (j+1), H T (x,(gridCut i+halfWidth)+y) := by
    simp only [centeredDensity, gridCenter]
    rw [intervalIntegral.integral_comp_add_left (f := fun x => H T (x,_)),
      cut_lower, cut_upper]
  unfold cellAverage
  simp_rw [inner_eq]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_add_left
      (f := fun y => ∫ x in gridCut j..gridCut (j+1), H T (x,y)), cut_lower, cut_upper]
  ring

/-- The cell means sum to the actual normalized period mean. -/
theorem periodMean_eq_grid {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hpos : ∀ p, 0 < vertical p (T p)) :
    periodMean T =
      (∑ i ∈ Finset.range 1024, ∑ j ∈ Finset.range 1024,
        cellAverage T halfWidth (gridCenter i j))/(1024:ℝ)^2 := by
  have hg : Continuous (Function.uncurry (fun y x : ℝ => H T (x,y))) :=
    (H_smooth hT hpos).continuous.comp (continuous_snd.prodMk continuous_fst)
  simp_rw [cellAverage_recenter, ← Finset.sum_div]
  rw [integrateGridSquare hg]
  unfold periodMean halfWidth
  field_simp [Real.pi_ne_zero]

/-- The two receipt bounds apply to the exact R42 density and mean once their
cell-midpoint and cell-Hessian inputs have been provided in real arithmetic. -/
theorem entropy_of_cell_bounds {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hpos : ∀ p, 0 < vertical p (T p)) (Mx My : ℕ → ℕ → ℝ)
    (hxx : ∀ i < 1024, ∀ j < 1024, ∀ y ∈ Icc (-halfWidth) halfWidth,
      ∀ x ∈ Icc (-halfWidth) halfWidth,
        iteratedDeriv 2 (centeredDensity T (gridCenter i j) y) x ≤ Mx i j)
    (hyy : ∀ i < 1024, ∀ j < 1024, ∀ y ∈ Icc (-halfWidth) halfWidth,
        iteratedDeriv 2 (fun u => centeredDensity T (gridCenter i j) u 0) y ≤ My i j)
    (hm : (∑ i ∈ Finset.range 1024, ∑ j ∈ Finset.range 1024, H T (gridCenter i j)) /
      (1024:ℝ)^2 ≤ (ABG4.Certificate.midpointUpper : ℝ))
    (he : (∑ i ∈ Finset.range 1024, ∑ j ∈ Finset.range 1024,
      (Mx i j+My i j)*halfWidth^2/6)/(1024:ℝ)^2 ≤ (ABG4.Certificate.quadratureError : ℝ)) :
    periodMean T < -(3549/1000000 : ℝ) := by
  apply ABG4.entropy_of_grid _ hm he
  rw [periodMean_eq_grid hT hpos, ← add_div, ← sum_add_distrib]
  gcongr with i hi
  rw [← sum_add_distrib]
  exact sum_le_sum fun j hj => cellAverage_upper hT hpos halfWidth_pos (gridCenter i j)
    (hxx i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
    (hyy i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))

end ABG4.Periodic
