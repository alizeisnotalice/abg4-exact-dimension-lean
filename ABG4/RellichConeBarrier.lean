module

public import Harmonic.OutwardPotential
import ABG4.RellichWedgeBarrier
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Positive Hölder barrier in a three-dimensional cone
-/

@[expose] public section

namespace ABG4.RellichCone

open Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Laplacian Topology

noncomputable section

/-- The vertical spherical coordinate measured from the apex. -/
def coneCosine (apex x : Ambient 3) : ℝ := (x - apex).ofLp 2 / dist x apex

/-- The angular profile between spherical latitudes `-3/4` and `1`. -/
def coneAngular (t : ℝ) : ℝ := 2 + Real.log (1 + t)

/-- The barrier is smoothly untruncated near the closed physical sector.
The clipping makes it continuous on the whole space, including the opposite axis. -/
def coneBarrier (apex x : Ambient 3) : ℝ :=
  dist x apex ^ (1 / 8 : ℝ) * (2 + Real.log (max (1 / 8) (1 + coneCosine apex x)))

private structure Jet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  near : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

private theorem Jet.mul {f g : ℝ → ℝ} {a b c d : ℝ} (F : Jet f a b) (G : Jet g c d) :
    Jet (fun s ↦ f s * g s) (a * g 0 + f 0 * c) (b * g 0 + 2 * a * c + f 0 * d) := by
  refine ⟨?_, F.first.mul G.first, ?_⟩
  · filter_upwards [F.near, G.near] with s fs gs using fs.mul gs
  have h := (F.second.mul G.first).add (F.first.mul G.second)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s ↦ deriv f s * g s + f s * deriv g s)
  · convert h using 1
    rw [F.first.deriv, G.first.deriv]
    ring
  · filter_upwards [F.near, G.near] with s fs gs using deriv_fun_mul fs gs

private theorem Jet.const_add {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (c : ℝ) :
    Jet (fun s ↦ c + f s) a b := by
  refine ⟨?_, F.first.const_add c, ?_⟩
  · filter_upwards [F.near] with s fs using fs.const_add c
  apply F.second.congr_of_eventuallyEq
  filter_upwards [F.near] with s fs using (fs.hasDerivAt.const_add c).deriv

private theorem rpow_sub_one {r : ℝ} (hr : 0 < r) (p : ℝ) :
    r ^ (p - 1) = r ^ p / r := by rw [Real.rpow_sub hr, Real.rpow_one]

private theorem Jet.rpow {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (hf : 0 < f 0) (p : ℝ) :
    Jet (fun s ↦ f s ^ p) (a * p * f 0 ^ p / f 0)
      (b * p * f 0 ^ p / f 0 + a ^ 2 * p * (p - 1) * f 0 ^ p / (f 0)^2) := by
  have hpos := F.first.continuousAt.eventually_mem (Ioi_mem_nhds hf)
  have fp := F.first.rpow_const (p := p) (Or.inl hf.ne')
  have fp' := F.first.rpow_const (p := p - 1) (Or.inl hf.ne')
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [F.near, hpos] with s hs hp
    exact (hs.hasDerivAt.rpow_const (Or.inl (ne_of_gt hp))).differentiableAt
  · convert fp using 1
    rw [rpow_sub_one hf]
    ring
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun s ↦ deriv f s * p * f s ^ (p - 1))
    · convert (F.second.mul_const p).mul fp' using 1
      rw [F.first.deriv, rpow_sub_one hf (p-1), rpow_sub_one hf p]
      field_simp
    · filter_upwards [F.near, hpos] with s hs hp using
        (hs.hasDerivAt.rpow_const (p := p) (Or.inl (ne_of_gt hp))).deriv

private theorem Jet.log {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (hf : f 0 ≠ 0) :
    Jet (fun s ↦ Real.log (f s)) (a / f 0) (b / f 0 - a^2 / (f 0)^2) := by
  have hNear := F.first.continuousAt.eventually_ne hf
  refine ⟨?_, F.first.log hf, ?_⟩
  · filter_upwards [F.near, hNear] with s fs hs using (fs.hasDerivAt.log hs).differentiableAt
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s ↦ deriv f s / f s)
  · convert F.second.div F.first hf using 1
    rw [F.first.deriv]
    field_simp
  · filter_upwards [F.near, hNear] with s fs hs using (fs.hasDerivAt.log hs).deriv

private def squareLine (r v s : ℝ) := r^2 + 2*v*s + s^2
private def heightLine (z e s : ℝ) := z + e*s

private theorem squareLine_jet (r v : ℝ) : Jet (squareLine r v) (2*v) 2 := by
  have h (s : ℝ) : HasDerivAt (squareLine r v) (2*v+2*s) s := by
    convert (((hasDerivAt_id s).const_mul (2*v)).const_add (r^2)).add
      ((hasDerivAt_id s).pow 2) using 1
    · funext x; rfl
    · norm_num
  refine ⟨.of_forall fun s ↦ (h s).differentiableAt, by simpa using h 0, ?_⟩
  rw [show deriv (squareLine r v) = fun s ↦ 2*v+2*s from funext fun s ↦ (h s).deriv]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2*v)

private theorem heightLine_jet (z e : ℝ) : Jet (heightLine z e) e 0 := by
  have h (s : ℝ) : HasDerivAt (heightLine z e) e s := by
    change HasDerivAt (fun t : ℝ ↦ z + e*t) e s
    convert ((hasDerivAt_id s).const_mul e).const_add z using 1
    · rfl
    · simp
  refine ⟨.of_forall fun s ↦ (h s).differentiableAt, h 0, ?_⟩
  rw [show deriv (heightLine z e) = fun _ ↦ e from funext fun s ↦ (h s).deriv]
  exact hasDerivAt_const _ _

private def radiusLine (r v s : ℝ) := √(squareLine r v s)

private theorem radiusLine_zero {r : ℝ} (hr : 0 ≤ r) (v : ℝ) : radiusLine r v 0 = r := by
  simp [radiusLine, squareLine, Real.sqrt_sq hr]

private theorem radiusLine_jet {r : ℝ} (hr : 0 < r) (v : ℝ) :
    Jet (radiusLine r v) (v/r) (1/r - v^2/r^3) := by
  have hv : 0 < squareLine r v 0 := by simpa [squareLine] using sq_pos_of_pos hr
  have h := (squareLine_jet r v).rpow hv (1/2)
  have hf : squareLine r v 0 = r^2 := by simp [squareLine]
  simp only [← Real.sqrt_eq_rpow, hf, Real.sqrt_sq hr.le] at h
  have h₁ : 2 * v * (1/2) * r / r^2 = v/r := by
    field_simp [hr.ne']
  have h₂ : 2 * (1/2) * r / r^2 + (2*v)^2 * (1/2) * (1/2-1) * r / (r^2)^2 =
      1/r - v^2/r^3 := by
    field_simp [hr.ne']
    ring
  rw [h₁, h₂] at h
  exact h

private def lineBarrier (r z v e s : ℝ) : ℝ :=
  (radiusLine r v s) ^ (1/8 : ℝ) *
    (2 + Real.log (1 + heightLine z e s * (radiusLine r v s)⁻¹))

private def lineAcceleration (r z v e : ℝ) : ℝ :=
  let p := (1/8 : ℝ)
  let q := r ^ p
  let A := coneAngular (z/r)
  let h := 1 + z/r
  let dr := v/r
  let ddr := 1/r - v^2/r^3
  let dw := -dr/r^2
  let ddw := -ddr/r^2 + 2*dr^2/r^3
  let dt := e/r + z*dw
  let ddt := 2*e*dw + z*ddw
  (ddr*p*q/r + dr^2*p*(p-1)*q/r^2)*A +
    2 * (dr*p*q/r) * (dt/h) + q * (ddt/h - dt^2/h^2)

private theorem lineBarrier_second {r z : ℝ} (hr : 0 < r) (ht : 0 < 1 + z/r) (v e : ℝ) :
    deriv (deriv (lineBarrier r z v e)) 0 = lineAcceleration r z v e := by
  have rs : radiusLine r v 0 = r := radiusLine_zero hr.le v
  have hrad := radiusLine_jet hr v
  have hpos : 0 < radiusLine r v 0 := rs.symm ▸ hr
  have hp := hrad.rpow hpos (1/8)
  have hi := hrad.rpow hpos (-1)
  simp only [Real.rpow_neg_one, rs] at hi
  have hi' : Jet (fun s ↦ (radiusLine r v s)⁻¹) (-(v/r)/r^2)
      (-(1/r - v^2/r^3)/r^2 + 2*(v/r)^2/r^3) := by
    convert hi using 1 <;> field_simp; ring
  have harg := ((heightLine_jet z e).mul hi').const_add 1
  have harg₀ : 1 + heightLine z e 0 * (radiusLine r v 0)⁻¹ ≠ 0 := by
    simpa [heightLine, rs, div_eq_mul_inv] using ht.ne'
  have hl := (harg.log harg₀).const_add 2
  have hf := hp.mul hl
  unfold lineBarrier
  rw [hf.second.deriv]
  simp only [lineAcceleration, coneAngular, heightLine, rs, mul_zero, add_zero, zero_mul, zero_add]
  simp only [div_eq_mul_inv, one_mul]


private theorem trace_acceleration {r x y z : ℝ} (hr : 0 < r) (ht : 0 < 1 + z/r)
    (hxyz : x^2 + y^2 + z^2 = r^2) :
    lineAcceleration r z x 0 + lineAcceleration r z y 0 + lineAcceleration r z z 1 =
      r ^ (1/8 : ℝ) / r^2 * (9/64 * coneAngular (z/r) - 1) := by
  simp only [lineAcceleration]
  generalize coneAngular (z/r) = A
  generalize r ^ (1/8 : ℝ) = q
  field_simp [hr.ne', ht.ne']
  ring_nf
  have hx : x^2 = r^2 - y^2 - z^2 := by linarith
  rw [hx]
  ring_nf
  have hden : r * z * 2 + r ^ 2 + z ^ 2 = (r+z)^2 := by ring
  have hz : 0 < r+z := by linarith [(lt_div_iff₀ hr).mp (show -1 < z/r by linarith)]
  rw [hden]
  field_simp [hz.ne']
  ring

/-- On the physical angular interval, the profile is bounded away from zero. -/
theorem coneAngular_bounds {t : ℝ} (hlo : -(3/4 : ℝ) ≤ t) (hhi : t ≤ 1) :
    (1/2 : ℝ) ≤ coneAngular t ∧ coneAngular t ≤ 3 := by
  have hLog₁ := Real.log_le_log (show 0 < (1/4 : ℝ) by norm_num) (show 1/4 ≤ 1+t by linarith)
  have hLog₄ : Real.log (1/4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_four_eq]
    ring
  have hLog₂ := Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)
  unfold coneAngular
  rw [hLog₄] at hLog₁
  constructor <;> linarith only [hLog₁, hLog₂, Real.log_two_lt_d9, hhi]


/-- Exact spherical angular operator for the logarithmic profile. -/
theorem coneAngular_operator {t : ℝ} (ht : -1 < t) :
    (1-t^2) * deriv (deriv coneAngular) t - 2*t * deriv coneAngular t = -1 := by
  have hAff (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hFirst (x : ℝ) (hx : -1 < x) : deriv coneAngular x = (1+x)⁻¹ := by
    change deriv (fun y : ℝ ↦ (2 : ℝ) + Real.log (1+y)) x = _
    rw [deriv_const_add (f := fun y : ℝ ↦ Real.log (1+y))]
    have hd := ((hAff x).log (by linarith)).deriv
    simpa only [one_div] using hd
  have hNear : deriv coneAngular =ᶠ[𝓝 t] (fun y ↦ (1+y)⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact hFirst y hy
  have hInv : deriv (fun y : ℝ ↦ (1+y)⁻¹) t = -1 / (1+t)^2 :=
    ((hAff t).inv (by linarith)).deriv
  rw [hFirst t ht, hNear.deriv.eq_of_nhds, hInv]
  field_simp [show (1+t) ≠ 0 by linarith]
  ring

/-- The closed cone is given in Cartesian coordinates without division by radius. -/
def closedCone (apex : Ambient 3) : Set (Ambient 3) :=
  {x | -(3/4 : ℝ) * dist x apex ≤ (x-apex).ofLp 2}

private theorem contDiffAt_coneCosine {apex x : Ambient 3} (hx : x ≠ apex) :
    ContDiffAt ℝ 3 (coneCosine apex) x := by
  have hShift : ContDiffAt ℝ 3 (fun w : Ambient 3 ↦ w - apex) x :=
    contDiffAt_id.sub contDiffAt_const
  have hr : ContDiffAt ℝ 3 (fun w : Ambient 3 ↦ dist w apex) x := by
    simpa only [dist_eq_norm] using hShift.norm ℝ (sub_ne_zero.mpr hx)
  let P : Ambient 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hCoord : ContDiffAt ℝ 3 (fun w : Ambient 3 ↦ (w-apex).ofLp 2) x :=
    P.contDiff.contDiffAt.comp x hShift
  exact hCoord.div hr (dist_ne_zero.mpr hx)

theorem isClosed_closedCone (apex : Ambient 3) : IsClosed (closedCone apex) := by
  have hShift : Continuous (fun w : Ambient 3 ↦ w - apex) := continuous_id.sub continuous_const
  let P : Ambient 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact isClosed_le (continuous_const.mul (continuous_id.dist continuous_const))
    (P.continuous.comp hShift)

private theorem coneCosine_le_one (apex x : Ambient 3) : coneCosine apex x ≤ 1 := by
  by_cases hx : x = apex
  · subst x
    simp [coneCosine]
  have hNorm : |(x-apex).ofLp 2| ≤ dist x apex := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x-apex) 2
  exact (div_le_one (dist_pos.mpr hx)).mpr ((le_abs_self _).trans hNorm)

private theorem coneCosine_lower {apex x : Ambient 3} (hx : x ∈ closedCone apex) :
    -(3/4 : ℝ) ≤ coneCosine apex x := by
  by_cases h : x = apex
  · subst x
    norm_num [coneCosine]
  exact (le_div_iff₀ (dist_pos.mpr h)).mpr hx

/-- At a graph point with slope at most one the physical epigraph lies in the cone. -/
theorem mem_closedCone_of_slope_one {apex x : Ambient 3}
    (h : -(√((x-apex).ofLp 0 ^ 2 + (x-apex).ofLp 1 ^ 2)) ≤ (x-apex).ofLp 2) :
    x ∈ closedCone apex := by
  let y := x-apex
  let hrad := √(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)
  let z := y.ofLp 2
  let r := dist x apex
  have hg : -hrad ≤ z := h
  have hh : 0 ≤ hrad := Real.sqrt_nonneg _
  have hr : 0 ≤ r := dist_nonneg
  have hsq : r^2 = hrad^2 + z^2 := by
    dsimp [r, hrad, z, y]
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    rfl
  change -(3/4 : ℝ) * r ≤ z
  by_cases hz : 0 ≤ z
  · linarith
  · have hz' : 0 ≤ -z := neg_nonneg.mpr (le_of_not_ge hz)
    have hzz : z^2 ≤ hrad^2 := by
      have ha : (-z)^2 ≤ hrad^2 := (sq_le_sq₀ hz' hh).mpr (by linarith)
      simpa using ha
    have hs : (-z)^2 ≤ ((3/4 : ℝ)*r)^2 := by nlinarith only [hsq, hzz]
    have ht := (sq_le_sq₀ hz' (show 0 ≤ (3/4 : ℝ)*r by positivity)).mp hs
    linarith

/-- Quantitative radial bounds, including the vertex where the barrier is zero. -/
theorem coneBarrier_bounds {apex x : Ambient 3} (hx : x ∈ closedCone apex) :
    (1/2 : ℝ) * dist x apex ^ (1/8 : ℝ) ≤ coneBarrier apex x ∧
      coneBarrier apex x ≤ 3 * dist x apex ^ (1/8 : ℝ) := by
  have hLo := coneCosine_lower hx
  have hHi := coneCosine_le_one apex x
  have h := coneAngular_bounds hLo hHi
  have hNonneg : 0 ≤ dist x apex ^ (1/8 : ℝ) := Real.rpow_nonneg dist_nonneg _
  rw [coneBarrier, max_eq_right (show 1/8 ≤ 1+coneCosine apex x by linarith)]
  change _ ≤ dist x apex ^ (1/8 : ℝ) * coneAngular (coneCosine apex x) ∧
    dist x apex ^ (1/8 : ℝ) * coneAngular (coneCosine apex x) ≤ _
  exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h.1 hNonneg,
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h.2 hNonneg⟩

@[simp] theorem coneBarrier_apex (apex : Ambient 3) : coneBarrier apex apex = 0 := by
  simp [coneBarrier]


private theorem coneBarrier_eq_near {apex x : Ambient 3} (hx : x ≠ apex)
    (hangle : 1/8 < 1 + coneCosine apex x) :
    coneBarrier apex =ᶠ[𝓝 x] (fun w ↦ dist w apex ^ (1/8 : ℝ) * coneAngular (coneCosine apex w)) := by
  have hC : ContinuousAt (fun w ↦ 1 + coneCosine apex w) x :=
    continuousAt_const.add (contDiffAt_coneCosine hx).continuousAt
  filter_upwards [hC.eventually_mem (Ioi_mem_nhds hangle)] with w hw
  rw [coneBarrier, max_eq_right (le_of_lt hw)]
  rfl

/-- The barrier has classical derivatives on a neighborhood of the punctured cone. -/
theorem contDiffAt_coneBarrier {apex x : Ambient 3} (hx : x ≠ apex)
    (ha : 1/8 < 1 + coneCosine apex x) : ContDiffAt ℝ 3 (coneBarrier apex) x := by
  have hr : ContDiffAt ℝ 3 (fun w : Ambient 3 ↦ dist w apex) x := by
    rw [show (fun w : Ambient 3 ↦ dist w apex) = (fun w ↦ ‖w-apex‖) from funext fun _ ↦ dist_eq_norm ..]
    exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  have hC := contDiffAt_coneCosine hx
  have hArg : ContDiffAt ℝ 3 (fun w ↦ 1 + coneCosine apex w) x := contDiffAt_const.add hC
  have hLog : ContDiffAt ℝ 3 (fun w ↦ Real.log (1 + coneCosine apex w)) x :=
    hArg.log (by linarith)
  exact ((hr.rpow_const_of_ne (p := (1/8 : ℝ)) (dist_ne_zero.mpr hx)).mul
    (contDiffAt_const.add hLog)).congr_of_eventuallyEq (coneBarrier_eq_near hx ha)

/-- Global continuity of the barrier with the clipped angular coefficient. -/
theorem continuous_coneBarrier (apex : Ambient 3) : Continuous (coneBarrier apex) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = apex
  · subst x
    have hBound (w : Ambient 3) : ‖coneBarrier apex w‖ ≤ 5 * dist w apex ^ (1/8 : ℝ) := by
      let t := max (1/8 : ℝ) (1 + coneCosine apex w)
      have hlt : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hle : t ≤ 2 := max_le (by norm_num) (by linarith [coneCosine_le_one apex w])
      have hlog₁ := Real.log_le_sub_one_of_pos hlt
      have hlog₂ := Real.log_le_log (show 0 < (1/8 : ℝ) by norm_num) (le_max_left (1/8 : ℝ)
        (1 + coneCosine apex w))
      have hlog₃ : Real.log (1/8 : ℝ) = -3 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
        norm_num
      rw [hlog₃] at hlog₂
      have hAbs : |2 + Real.log t| ≤ 5 := abs_le.mpr
        ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
      rw [coneBarrier, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hAbs (Real.rpow_nonneg (dist_nonneg (x := w) (y := apex)) (1/8 : ℝ))
    rw [ContinuousAt, coneBarrier_apex]
    apply squeeze_zero_norm hBound
    have hr : Continuous (fun w : Ambient 3 ↦ dist w apex ^ (1/8 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/8 : ℝ))).comp
        (continuous_id.dist continuous_const)
    simpa using (hr.continuousAt (x := apex)).tendsto.const_mul (5 : ℝ)
  · have hC := (contDiffAt_coneCosine hx).continuousAt
    have hA : ContinuousAt (fun w ↦ max (1/8 : ℝ) (1 + coneCosine apex w)) x :=
      continuousAt_const.max (continuousAt_const.add hC)
    have hN : max (1/8 : ℝ) (1 + coneCosine apex x) ≠ 0 :=
      ne_of_gt ((by norm_num : 0 < (1/8 : ℝ)).trans_le (le_max_left ..))
    have hLog : ContinuousAt (fun w ↦ Real.log (max (1/8 : ℝ) (1 + coneCosine apex w))) x :=
      (Real.continuousAt_log_iff.mpr hN).comp
        (f := fun w : Ambient 3 ↦ max (1/8 : ℝ) (1 + coneCosine apex w)) (x := x) hA
    have hr : Continuous (fun w : Ambient 3 ↦ dist w apex ^ (1/8 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/8 : ℝ))).comp
        (continuous_id.dist continuous_const)
    exact hr.continuousAt.mul (continuousAt_const.add hLog)

private theorem second_along {f : Ambient 3 → ℝ} {x : Ambient 3}
    (hf : ContDiffAt ℝ 2 f x) (v : Ambient 3) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = iteratedFDeriv ℝ 2 f x ![v,v] := by
  let L : ℝ →L[ℝ] Ambient 3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : Ambient 3 → ℝ := fun y ↦ f (x+y)
  have hg : ContDiffAt ℝ 2 g 0 :=
    (show ContDiffAt ℝ 2 f (x + 0) by simpa using hf).comp _ (by fun_prop)
  obtain ⟨D, hD, hD0, hgD⟩ := hg.contDiffOn' (m := 2) (by norm_num) (by simp)
  have hpre : IsOpen (L ⁻¹' D) := hD.preimage L.continuous
  have hz : L 0 ∈ D := by simpa using hD0
  have hh := L.iteratedFDerivWithin_comp_right (by simpa using hgD : ContDiffOn ℝ 2 g D)
    hD.uniqueDiffOn hpre.uniqueDiffOn hz (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen 2 hpre (show 0 ∈ L ⁻¹' D from hz),
    iteratedFDerivWithin_of_isOpen 2 hD hz] at hh
  change deriv (deriv (g ∘ L)) 0 = _
  rw [show deriv (deriv (g ∘ L)) = iteratedDeriv 2 (g ∘ L) by
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]]
  rw [iteratedDeriv_eq_iteratedFDeriv, hh, L.map_zero]
  have hShift : iteratedFDeriv ℝ 2 g 0 = iteratedFDeriv ℝ 2 f x := by
    simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := f) 2 x 0
  rw [hShift]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp [L]

/-- Exact three-dimensional Laplacian on the punctured closed cone. -/
theorem coneBarrier_laplacian_eq {apex x : Ambient 3} (hx : x ≠ apex) (hc : x ∈ closedCone apex) :
    (Δ (coneBarrier apex)) x = dist x apex ^ (1/8 : ℝ) / (dist x apex)^2 *
      (9/64 * coneAngular (coneCosine apex x) - 1) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let r := dist x apex
  let X := (x-apex).ofLp 0
  let Y := (x-apex).ofLp 1
  let Z := (x-apex).ofLp 2
  have hr : 0 < r := dist_pos.mpr hx
  have hsum : X^2 + Y^2 + Z^2 = r^2 := by
    rw [show r = ‖x-apex‖ from dist_eq_norm .., EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hLow := coneCosine_lower hc
  have ha : 1/8 < 1 + coneCosine apex x := by linarith
  have ht : 0 < 1 + Z/r := by change 0 < 1 + coneCosine apex x; linarith
  have hNear0 := coneBarrier_eq_near hx ha
  have hSecond (i : Fin 3) := second_along ((contDiffAt_coneBarrier hx ha).of_le (by norm_num)) (e i)
  have hCoord (i j : Fin 3) (s : ℝ) :
      (x + s • e i - apex).ofLp j = (x-apex).ofLp j + if j = i then s else 0 := by
    by_cases hij : j = i <;> simp [e, EuclideanSpace.basisFun_apply, hij, add_sub_right_comm]
  have hRad (i : Fin 3) (s : ℝ) : dist (x + s • e i) apex = radiusLine r ((x-apex).ofLp i) s := by
    have hSq := EuclideanSpace.real_norm_sq_eq (x + s • e i - apex)
    rw [Fin.sum_univ_three] at hSq
    simp only [hCoord] at hSq
    simp only [radiusLine, dist_eq_norm, squareLine]
    rw [← Real.sqrt_sq (norm_nonneg (x + s • e i - apex))]
    congr 1
    rw [hSq]
    have hsum' : (x.ofLp 0 - apex.ofLp 0)^2 + (x.ofLp 1 - apex.ofLp 1)^2 +
        (x.ofLp 2 - apex.ofLp 2)^2 = r^2 := hsum
    fin_cases i <;> norm_num <;> nlinarith only [hsum']
  have hLine (i : Fin 3) :
      deriv (deriv (fun t : ℝ ↦ coneBarrier apex (x+t • e i))) 0 =
        lineAcceleration r Z ((x-apex).ofLp i) (if (2 : Fin 3) = i then 1 else 0) := by
    have htend : Tendsto (fun t : ℝ ↦ x+t • e i) (𝓝 0) (𝓝 x) := by
      have hCont : Continuous (fun t : ℝ ↦ x+t • e i) := by fun_prop
      simpa using hCont.continuousAt.tendsto (x := (0 : ℝ))
    have hNear := hNear0.comp_tendsto htend
    have hEq : (fun t : ℝ ↦ coneBarrier apex (x+t • e i)) =ᶠ[𝓝 0]
        lineBarrier r Z ((x-apex).ofLp i) (if (2 : Fin 3) = i then 1 else 0) := by
      filter_upwards [hNear] with s hs
      have hZ : (x + s • e i - apex).ofLp 2 =
          heightLine Z (if (2 : Fin 3) = i then 1 else 0) s := by
        rw [hCoord]
        by_cases hi : (2 : Fin 3) = i <;> simp [hi, heightLine, Z]
      change coneBarrier apex (x+s • e i) = _ at hs
      rw [hs]
      change dist (x+s • e i) apex ^ (1/8 : ℝ) *
        (2 + Real.log (1 + (x+s • e i - apex).ofLp 2 / dist (x+s • e i) apex)) = _
      rw [hRad, hZ]
      rfl
    rw [hEq.deriv.deriv.eq_of_nhds, lineBarrier_second hr ht]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [Fin.sum_univ_three, ← hSecond 0, ← hSecond 1, ← hSecond 2, hLine]
  change lineAcceleration r Z X 0 + lineAcceleration r Z Y 0 + lineAcceleration r Z Z 1 = _
  exact trace_acceleration hr ht hsum

/-- The barrier is superharmonic on the punctured physical cone. -/
theorem coneBarrier_laplacian_nonpos {apex x : Ambient 3} (hx : x ≠ apex) (hc : x ∈ closedCone apex) :
    (Δ (coneBarrier apex)) x ≤ 0 := by
  rw [coneBarrier_laplacian_eq hx hc]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have h := (coneAngular_bounds (coneCosine_lower hc) (coneCosine_le_one apex x)).2
  linarith


/-- Comparison in a compact cone cap with zero or nonpositive data on its
physical part and upper bound `M` on the spherical part. -/
theorem le_coneBarrier_radial {K V : Set (Ambient 3)} {u : Ambient 3 → ℝ}
    {apex : Ambient 3} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hK : IsCompact K) (hVK : V ⊆ K) (hV : IsOpen V) (ha : apex ∉ V)
    (hCone : K ⊆ closedCone apex) (hC : ContinuousOn u K)
    (hSub : ∀ x ∈ V, ContDiffAt ℝ 2 u x ∧ 0 ≤ (Δ u) x)
    (hBound : ∀ x ∈ K, u x ≤ M)
    (hFace : ∀ x ∈ K \ V, u x ≤ 0 ∨ dist x apex = R) :
    ∀ x ∈ K, u x ≤ 6 * M * (dist x apex / R) ^ (1/8 : ℝ) := by
  intro x hx
  by_cases hM0 : M = 0
  · simpa [hM0] using hBound x hx
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let q := R ^ (1/8 : ℝ)
  let k := 2 * M / q
  have hq : 0 < q := Real.rpow_pos_of_pos hR _
  have hk : 0 < k := div_pos (by positivity) hq
  let f := u - k • coneBarrier apex
  have hCf : ContinuousOn f K := hC.sub ((continuous_coneBarrier apex).const_smul k).continuousOn
  have hBoundary (y : Ambient 3) (hy : y ∈ K \ V) : f y ≤ 0 := by
    have hb := coneBarrier_bounds (hCone hy.1)
    change u y - k * coneBarrier apex y ≤ 0
    rcases hFace y hy with hleft | hright
    · have hNonneg : 0 ≤ coneBarrier apex y :=
        (mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg _)).trans hb.1
      linarith [mul_nonneg hk.le hNonneg]
    · have hb' : (1/2 : ℝ) * q ≤ coneBarrier apex y := by simpa only [hright, q] using hb.1
      have hkq : k * ((1/2 : ℝ) * q) = M := by
        dsimp [k]
        field_simp [hq.ne']
      have hmul := mul_le_mul_of_nonneg_left hb' hk.le
      linarith [hBound y hy.1]
  have hf : f x ≤ 0 := by
    by_contra! hfx
    obtain ⟨y, hy, hyMax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hCf
    have hyPos : 0 < f y := hfx.trans_le (hyMax hx)
    have hyV : y ∈ V := by
      by_contra hyp
      exact (not_le_of_gt hyPos) (hBoundary y ⟨hy, hyp⟩)
    have hyA : y ≠ apex := fun e ↦ ha (e ▸ hyV)
    have hcos := coneCosine_lower (hCone hy)
    have hCd : ContDiffAt ℝ 2 (coneBarrier apex) y :=
      (contDiffAt_coneBarrier hyA (by linarith)).of_le (by norm_num)
    have hDv : (Δ (coneBarrier apex)) y < 0 := by
      rw [coneBarrier_laplacian_eq hyA (hCone hy)]
      have hAng := (coneAngular_bounds hcos (coneCosine_le_one apex y)).2
      have hPow : 0 < dist y apex ^ (1/8 : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hyA) _
      exact mul_neg_of_pos_of_neg (div_pos hPow (sq_pos_of_pos (dist_pos.mpr hyA))) (by linarith)
    have hFu : ContDiffAt ℝ 2 f y := (hSub y hyV).1.sub (hCd.const_smul k)
    have hMax : IsLocalMax f y := hyMax.isLocalMax (Filter.mem_of_superset (hV.mem_nhds hyV) hVK)
    have hNeg := ABG4.Rellich.laplacian_nonpos_of_localMax hFu hMax
    have heq : (Δ f) y = (Δ u) y - k * (Δ (coneBarrier apex)) y := by
      change (Δ (u - fun z ↦ k • coneBarrier apex z)) y = _
      rw [(hSub y hyV).1.laplacian_sub (hCd.const_smul k)]
      change (Δ u) y - (Δ (k • coneBarrier apex)) y = _
      rw [laplacian_smul k hCd]
      rfl
    linarith [(hSub y hyV).2, mul_neg_of_pos_of_neg hk hDv]
  have hU : u x ≤ k * coneBarrier apex x := sub_nonpos.mp hf
  calc
    u x ≤ k * coneBarrier apex x := hU
    _ ≤ k * (3 * dist x apex ^ (1/8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (coneBarrier_bounds (hCone hx)).2 hk.le
    _ = _ := by
      rw [Real.div_rpow dist_nonneg hR.le]
      dsimp [k, q]
      ring

/-- The cone barrier gives the Hölder comparison for the actual outward
Brownian flux potential on a bounded spherical cap around a graph point. -/
theorem planarFluxPotential_le_cone_holder {D : Set (Ambient 3)} {apex : Ambient 3} {H R M : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) (ha : apex ∉ D)
    (hR : 0 < R) (hM : 0 ≤ M) (hCone : D ∩ ball apex R ⊆ closedCone apex)
    (hC : ContinuousOn (planarFluxPotential (n := 2) D) (closure (D ∩ ball apex R)))
    (hBound : ∀ x ∈ closure (D ∩ ball apex R), planarFluxPotential (n := 2) D x ≤ M) :
    ∀ x ∈ closure (D ∩ ball apex R),
      planarFluxPotential (n := 2) D x ≤ 6 * M * (dist x apex / R) ^ (1/8 : ℝ) := by
  let V := D ∩ ball apex R
  have hV : IsOpen V := hD.inter isOpen_ball
  have hb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hCl : closure V ⊆ closedBall apex R :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hH := harmonicOnNhd_planarFluxPotential hD hUpper hLower
  refine le_coneBarrier_radial hR hM hb.isCompact_closure subset_closure hV
    (fun h ↦ ha h.1) (closure_minimal hCone (isClosed_closedCone apex)) hC ?_ hBound ?_
  · intro x hx
    have hg := hH x hx.1
    exact ⟨hg.1, le_of_eq hg.2.self_of_nhds.symm⟩
  · intro x hx
    by_cases hxD : x ∈ D
    · have hxR : x ∉ ball apex R := fun h ↦ hx.2 ⟨hxD, h⟩
      exact Or.inr (le_antisymm (mem_closedBall.mp (hCl hx.1))
        (le_of_not_gt (fun h ↦ hxR (mem_ball.mpr h))))
    · exact Or.inl (le_of_eq (planarFluxPotential_eq_zero_of_notMem hD hxD))


/-- A local cone inclusion gives explicit exterior balls at every smaller scale. -/
theorem exteriorBalls_of_localCone {D : Set (Ambient 3)} {apex : Ambient 3} {R : ℝ}
    (hCone : D ∩ ball apex R ⊆ closedCone apex) :
    ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3, dist z apex ≤ s ∧ ball z ((1/16 : ℝ)*s) ⊆ Dᶜ := by
  intro s hs hsR
  let e : Ambient 3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let z := apex - (s/2) • e
  have he : ‖e‖ = 1 := by simp [e]
  have hdz : dist z apex = s/2 := by
    rw [dist_eq_norm, show z-apex = -((s/2) • e) by dsimp [z]; abel,
      norm_neg, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  refine ⟨z, by linarith, fun w hw ↦ ?_⟩
  have hW := mem_ball.mp hw
  have hB : w ∈ ball apex R := by
    rw [mem_ball]
    linarith [dist_triangle w z apex]
  have hVert : (w-z).ofLp 2 ≤ dist w z := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (w-z) 2)
  have hZ : (w-apex).ofLp 2 = (w-z).ofLp 2 - s/2 := by
    have hv : w-apex = (w-z) - (s/2) • e := by dsimp [z]; abel
    rw [hv]
    simp [e, EuclideanSpace.single]
  intro hD
  have hLat := hCone ⟨hD, hB⟩
  change -(3/4 : ℝ) * dist w apex ≤ (w-apex).ofLp 2 at hLat
  linarith [dist_triangle w z apex]

/-- Pointwise local cone inclusions at the frontier suffice for continuity of
the zero-extended Brownian flux potential, including corners and vertices. -/
theorem continuous_planarFluxPotential_of_localCones {D : Set (Ambient 3)} {H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x)
    (hGeo : ∀ p ∈ frontier D, ∃ R : ℝ, 0 < R ∧ D ∩ ball p R ⊆ closedCone p) :
    Continuous (planarFluxPotential (n := 2) D) := by
  apply continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower
  intro p hp
  obtain ⟨R, hR, hCone⟩ := hGeo p hp
  exact ⟨1/16, R, by norm_num, hR, exteriorBalls_of_localCone hCone⟩

/-- With a local cone at each boundary point, the Hölder cap estimate uses
only the slab bound and the cap radius for its amplitude. -/
theorem planarFluxPotential_le_cone_holder_of_localCones {D : Set (Ambient 3)} {apex : Ambient 3}
    {H R : ℝ} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) (ha : apex ∈ frontier D)
    (hR : 0 < R) (hCone : D ∩ ball apex R ⊆ closedCone apex)
    (hGeo : ∀ p ∈ frontier D, ∃ r : ℝ, 0 < r ∧ D ∩ ball p r ⊆ closedCone p) :
    ∀ x ∈ closure (D ∩ ball apex R), planarFluxPotential (n := 2) D x ≤
      6 * (max H 0 + R) * (dist x apex / R) ^ (1/8 : ℝ) := by
  have haD : apex ∉ D := by
    rw [frontier, hD.interior_eq] at ha
    exact ha.2
  have haH : planarHeight (n := 2) apex ≤ 0 := le_of_not_gt (fun h ↦ haD (hUpper h))
  have hM : 0 ≤ max H 0 + R := add_nonneg (le_max_right ..) hR.le
  have hCont := continuous_planarFluxPotential_of_localCones hD hUpper hLower hGeo
  apply planarFluxPotential_le_cone_holder hD hUpper hLower haD hR hM hCone hCont.continuousOn
  intro x hx
  by_cases hxD : x ∈ D
  · have hCL : closure (D ∩ ball apex R) ⊆ closedBall apex R :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
    have hxR := mem_closedBall.mp (hCL hx)
    have hHeight : planarHeight (n := 2) x ≤ planarHeight (n := 2) apex + dist x apex := by
      have hh : |(x-apex).ofLp 2| ≤ dist x apex := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x-apex) 2
      have hh' : |planarHeight (n := 2) x - planarHeight (n := 2) apex| ≤ dist x apex := hh
      linarith [(le_abs_self _).trans hh']
    have hMean : -H ≤ meanExitHeight (n := 2) D x := by
      let μ := harmonicMeasure D x
      let : IsProbabilityMeasure μ :=
        firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit x hLower)
      change -H ≤ ∫ y, planarHeight y ∂μ
      calc
        -H = ∫ _ : Ambient 3, -H ∂μ := by simp
        _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_planarHeight_harmonicMeasure hD hUpper hLower x)
          (by
            filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower x] with y hy
            simpa only [min_eq_left (hLower x hxD)] using hy.1)
    change planarHeight x - meanExitHeight D x ≤ _
    linarith [le_max_left H (0 : ℝ)]
  · rw [planarFluxPotential_eq_zero_of_notMem hD hxD]
    exact hM

#print axioms coneAngular_bounds
#print axioms coneAngular_operator
#print axioms mem_closedCone_of_slope_one
#print axioms continuous_coneBarrier
#print axioms coneBarrier_bounds
#print axioms coneBarrier_laplacian_eq
#print axioms coneBarrier_laplacian_nonpos
#print axioms le_coneBarrier_radial
#print axioms planarFluxPotential_le_cone_holder
#print axioms exteriorBalls_of_localCone
#print axioms continuous_planarFluxPotential_of_localCones
#print axioms planarFluxPotential_le_cone_holder_of_localCones

end

end ABG4.RellichCone
