module

public import ABG4.CoarseCone
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace ABG4.Cone
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/- The one-variable jet uses the ordinary derivative, so tracing its three
coordinate-line instances computes the Cartesian Laplacian. -/
private structure Jet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  near : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ f s
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

private theorem Jet.mul {f g : ℝ → ℝ} {a b c d : ℝ}
    (F : Jet f a b) (G : Jet g c d) :
    Jet (fun s => f s * g s) (a*g 0+f 0*c) (b*g 0+2*a*c+f 0*d) := by
  refine ⟨?_, F.first.mul G.first, ?_⟩
  · filter_upwards [F.near, G.near] with s fs gs using fs.mul gs
  have h := (F.second.mul G.first).add (F.first.mul G.second)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv f s*g s + f s*deriv g s)
  · convert h using 1
    rw [F.first.deriv, G.first.deriv]
    ring
  · filter_upwards [F.near, G.near] with s fs gs using deriv_fun_mul fs gs

private theorem Jet.affine {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (k c : ℝ) :
    Jet (fun s => k*f s+c) (k*a) (k*b) := by
  refine ⟨?_, (F.first.const_mul k).add_const c, ?_⟩
  · filter_upwards [F.near] with s fs using (fs.const_mul k).add_const c
  apply (F.second.const_mul k).congr_of_eventuallyEq
  filter_upwards [F.near] with s fs using ((fs.hasDerivAt.const_mul k).add_const c).deriv

private theorem Jet.sqrt {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (hv : 0 < f 0) :
    Jet (fun s => √(f s)) (a/(2*√(f 0)))
      (b/(2*√(f 0))-a^2/(4*(√(f 0))^3)) := by
  have nearPos := F.first.continuousAt.eventually_mem (Ioi_mem_nhds hv)
  have hp : 0 < √(f 0) := Real.sqrt_pos.2 hv
  refine ⟨?_, F.first.sqrt hv.ne', ?_⟩
  · filter_upwards [F.near, nearPos] with s fs hs using
      (fs.hasDerivAt.sqrt (ne_of_gt hs)).differentiableAt
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv f s/(2*√(f s)))
  · convert F.second.div ((F.first.sqrt hv.ne').const_mul 2) (by positivity) using 1
    rw [F.first.deriv]
    field_simp
    ring
  · filter_upwards [F.near, nearPos] with s fs hs using (fs.hasDerivAt.sqrt (ne_of_gt hs)).deriv

private theorem Jet.inv {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) (hv : f 0 ≠ 0) :
    Jet (fun s => (f s)⁻¹) (-a/(f 0)^2)
      (-b/(f 0)^2+2*a^2/(f 0)^3) := by
  have nearNe := F.first.continuousAt.eventually_ne hv
  refine ⟨?_, F.first.inv hv, ?_⟩
  · filter_upwards [F.near, nearNe] with s fs hs using fs.inv hs
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => -(deriv f s)/(f s)^2)
  · convert F.second.neg.div (F.first.pow 2) (pow_ne_zero _ hv) using 1
    simp only [Pi.pow_apply, Pi.neg_apply, F.first.deriv]
    field_simp
    ring
  · filter_upwards [F.near, nearNe] with s fs hs using (fs.hasDerivAt.inv hs).deriv

private theorem Jet.poly {f : ℝ → ℝ} {a b : ℝ} (F : Jet f a b) :
    Jet (fun s => q (f s)) (deriv q (f 0)*a)
      (deriv (deriv q) (f 0)*a^2+deriv q (f 0)*b) := by
  have D (s : ℝ) : HasDerivAt q (deriv q s) s := barrierPolynomial.differentiableAt.hasDerivAt
  have D2 (s : ℝ) : HasDerivAt (deriv q) (deriv (deriv q) s) s := by
    have d1 : deriv q = fun t => barrierPolynomial.derivative.eval t := funext fun _ => barrierPolynomial.deriv
    rw [d1]
    exact barrierPolynomial.derivative.differentiableAt.hasDerivAt
  refine ⟨?_, (D _).comp 0 F.first, ?_⟩
  · filter_upwards [F.near] with s fs using ((D _).comp s fs.hasDerivAt).differentiableAt
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv q (f s)*deriv f s)
  · convert ((D2 _).comp 0 F.first).mul F.second using 1
    · rfl
    · simp only [F.first.deriv, Function.comp_apply]
      ring
  · filter_upwards [F.near] with s fs using ((D _).comp s fs.hasDerivAt).deriv

def affineLine (z e s : ℝ) := z+e*s
def squareLine (r v s : ℝ) := r^2+2*v*s+s^2

private theorem affine_jet (z e : ℝ) : Jet (affineLine z e) e 0 := by
  have H (s : ℝ) : HasDerivAt (affineLine z e) e s := by
    change HasDerivAt (fun x : ℝ => z+e*x) e s
    convert ((hasDerivAt_id s).const_mul e).const_add z using 1
    · rfl
    · ring
  exact ⟨.of_forall fun s => (H s).differentiableAt, H _, by
    rw [show deriv (affineLine z e) = fun _ => e from funext fun s => (H s).deriv]
    exact hasDerivAt_const _ _⟩

private theorem square_jet (r v : ℝ) : Jet (squareLine r v) (2*v) 2 := by
  have H (s : ℝ) : HasDerivAt (squareLine r v) (2*v+2*s) s := by
    change HasDerivAt (fun x : ℝ => r^2+2*v*x+x^2) (2*v+2*s) s
    convert (((hasDerivAt_id s).const_mul (2*v)).const_add (r^2)).add ((hasDerivAt_id s).pow 2) using 1
    · funext x
      rfl
    · norm_num
  refine ⟨.of_forall fun s => (H s).differentiableAt, by simpa using H 0, ?_⟩
  rw [show deriv (squareLine r v) = fun s => 2*v+2*s from funext fun s => (H s).deriv]
  simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2*v)

/-- The restriction to a Cartesian line through radius r and height z.
Here v is the displacement along the selected axis and e its vertical component. -/
noncomputable def lineBarrier (r z v e s : ℝ) : ℝ :=
  let rad := √(squareLine r v s)
  √rad * q ((-25/41)*(affineLine z e s * rad⁻¹)+25/41)

private noncomputable def lineAcceleration (r u z v e : ℝ) : ℝ :=
  let t := (-25/41)*(z*r⁻¹)+25/41
  let dr := v/r
  let ddr := 1/r - v^2/r^3
  let dh := dr/(2*u)
  let ddh := ddr/(2*u) - dr^2/(4*u^3)
  let w := r⁻¹
  let dw := -dr/r^2
  let ddw := -ddr/r^2 + 2*dr^2/r^3
  let dt := (-25/41)*(e*w + z*dw)
  let ddt := (-25/41)*(2*e*dw+z*ddw)
  ddh*q t + 2*dh*(deriv q t*dt) +
    u*(deriv (deriv q) t*dt^2+deriv q t*ddt)

private theorem line_second {r : ℝ} (hr : 0 < r) (z v e : ℝ) :
    deriv (deriv (lineBarrier r z v e)) 0 = lineAcceleration r (√r) z v e := by
  let f := squareLine r v
  have hf : f 0 = r^2 := by simp [f,squareLine]
  have rs : √(f 0) = r := by rw [hf, Real.sqrt_sq hr.le]
  have base := (square_jet r v).sqrt (by simpa [squareLine] using sq_pos_of_pos hr)
  change Jet (fun s => √(f s)) _ _ at base
  have rad : Jet (fun s => √(f s)) (v/r) (1/r-v^2/r^3) := by
    convert base using 1 <;> rw [show √(squareLine r v 0) = r from rs]
    · field_simp
    · field_simp
      ring
  have HH := rad.sqrt (by simpa [rs] using hr)
  have WW := rad.inv (by simpa [rs] using hr.ne')
  have TT := ((affine_jet z e).mul WW).affine (-25/41) (25/41)
  have UU := HH.mul TT.poly
  change deriv (deriv (lineBarrier r z v e)) 0 = _
  convert UU.second.deriv using 1
  · rfl
  · simp only [lineAcceleration, affineLine, rs, mul_zero, add_zero, zero_mul, zero_add]

/-- The barrier as a function on three Cartesian coordinates, with apex at zero. -/
noncomputable def cartesianBarrier (x y z : ℝ) : ℝ :=
  let r := √(x^2+y^2+z^2)
  √r*q ((-25/41)*(z*r⁻¹)+25/41)

/-- Trace of the three actual pure second derivatives in Cartesian coordinates. -/
noncomputable def cartesianLaplacian (x y z : ℝ) : ℝ :=
  deriv (deriv (fun s => cartesianBarrier (x+s) y z)) 0 +
  deriv (deriv (fun s => cartesianBarrier x (y+s) z)) 0 +
  deriv (deriv (fun s => cartesianBarrier x y (z+s))) 0

private theorem trace_acceleration {r x y z : ℝ} (hr : 0 < r)
    (H : x^2+y^2+z^2 = r^2) :
    lineAcceleration r (√r) z x 0 + lineAcceleration r (√r) z y 0 +
    lineAcceleration r (√r) z z 1 =
    angularOperator ((1-z/r)/(41/25))/(r*√r) := by
  let t := (-25/41)*(z*r⁻¹)+25/41
  have ht : (1-z/r)/(41/25) = t := by dsimp [t]; ring
  rw [angularOperator, ht]
  simp only [lineAcceleration]
  change _ = ((50*t/41-t^2)*deriv (deriv q) t+(50/41-2*t)*deriv q t+3/4*q t)/(r*√r)
  generalize HA : q t = A
  generalize HB : deriv q t = B
  generalize HC : deriv (deriv q) t = C
  -- Factor all powers of r through u=sqrt(r) before eliminating x².
  have uPos : 0 < √r := Real.sqrt_pos.2 hr
  have ru : (√r)^2 = r := Real.sq_sqrt hr.le
  generalize hu : √r = u at *
  have hx : x^2 = r^2-y^2-z^2 := by linarith
  dsimp [t] at *
  rw [← ru] at hx ⊢
  field_simp [uPos.ne']
  ring_nf
  rw [hx]
  ring

theorem cartesian_laplacian_eq {x y z r : ℝ}
    (hr : 0 < r) (H : x^2+y^2+z^2 = r^2) :
    cartesianLaplacian x y z = angularOperator ((1-z/r)/(41/25))/(r*√r) := by
  have XX : (fun s => cartesianBarrier (x+s) y z) = lineBarrier r z x 0 := by
    funext s
    have h : (x+s)^2+y^2+z^2 = squareLine r x s := by unfold squareLine; linarith only [H]
    simp [cartesianBarrier, lineBarrier, h, affineLine]
  have YY : (fun s => cartesianBarrier x (y+s) z) = lineBarrier r z y 0 := by
    funext s
    have h : x^2+(y+s)^2+z^2 = squareLine r y s := by unfold squareLine; linarith only [H]
    simp [cartesianBarrier, lineBarrier, h, affineLine]
  have ZZ : (fun s => cartesianBarrier x y (z+s)) = lineBarrier r z z 1 := by
    funext s
    have h : x^2+y^2+(z+s)^2 = squareLine r z s := by unfold squareLine; linarith only [H]
    simp [cartesianBarrier, lineBarrier, h, affineLine]
  rw [cartesianLaplacian, XX, YY, ZZ, line_second hr, line_second hr, line_second hr]
  exact trace_acceleration hr H

theorem cartesian_superharmonic {x y z r : ℝ} (hr : 0 < r)
    (H : x^2+y^2+z^2 = r^2) (slope : -(13/16)*√(x^2+y^2) ≤ z) :
    cartesianLaplacian x y z ≤ 0 := by
  have rr : r^2 = z^2 + (√(x^2+y^2))^2 := by
    rw [Real.sq_sqrt (by positivity : 0≤x^2+y^2)]
    linarith
  have a := angle_from_slope (Real.sqrt_nonneg _) hr rr slope
  rw [cartesian_laplacian_eq hr H]
  exact div_nonpos_of_nonpos_of_nonneg (angular_supersolution a.1 a.2) (by positivity)

end ABG4.Cone
