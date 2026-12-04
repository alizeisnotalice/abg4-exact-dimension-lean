module

public import ABG4.PeriodicInterval

@[expose] public section
namespace ABG4.ModalPartialJet

open Finset
open scoped ContDiff
open ABG4.Periodic

/-- Partial derivative orders in the two phase directions and the height. -/
structure Index where
  u : ℕ := 0
  v : ℕ := 0
  z : ℕ := 0
deriving DecidableEq, Repr

def Index.upU (a : Index) : Index := { a with u := a.u+1 }
def Index.upV (a : Index) : Index := { a with v := a.v+1 }
def Index.upZ (a : Index) : Index := { a with z := a.z+1 }
def zero : Index := {}
def eU : Index := zero.upU
def eV : Index := zero.upV
def eZ : Index := zero.upZ

/-- The four masks in the differentiated cosine. -/
noncomputable def cycle (n : ℕ) (x : ℝ) : ℝ :=
  if n % 4 = 0 then Real.cos x else if n % 4 = 1 then -Real.sin x
  else if n % 4 = 2 then -Real.cos x else Real.sin x

theorem cycle_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cycle n) (cycle (n+1) x) x := by
  have hm : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 4
  · rw [show cycle n = Real.cos from funext fun y => by simp [cycle,h]]
    simpa [cycle, h, Nat.add_mod] using Real.hasDerivAt_cos x
  · rw [show cycle n = -Real.sin from funext fun y => by simp [cycle,h]]
    simpa [cycle, h, Nat.add_mod] using (Real.hasDerivAt_sin x).neg
  · rw [show cycle n = -Real.cos from funext fun y => by simp [cycle,h]]
    simpa [cycle, h, Nat.add_mod] using (Real.hasDerivAt_cos x).neg
  · rw [show cycle n = Real.sin from funext fun y => by simp [cycle,h]]
    simpa [cycle, h, Nat.add_mod] using Real.hasDerivAt_sin x

theorem cycle_abs (n : ℕ) (x : ℝ) : |cycle n x| ≤ 1 := by
  unfold cycle
  split_ifs <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

theorem cycle_smooth (k : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (cycle k) := by
  unfold cycle
  split_ifs <;> fun_prop

noncomputable def rate (m : ℕ) : ℝ := -Real.sqrt (m:ℝ)

noncomputable def coefficient (a : Index) (m : ℕ) (k : ℤ × ℤ) : ℝ :=
  (k.1:ℝ)^a.u * (k.2:ℝ)^a.v * (rate m)^a.z

noncomputable def mode (a : Index) (m : ℕ) (k : ℤ × ℤ) (q : Phase) (z : ℝ) : ℝ :=
  coefficient a m k * (Real.exp (rate m*z) * cycle (a.u+a.v) ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2))

noncomputable def linearPart (a : Index) (z : ℝ) : ℝ :=
  if a.u+a.v = 0 then
    match a.z with
    | 0 => z - 523/500
    | 1 => 1
    | _ => 0
  else 0

noncomputable def raw (a : Index) (q : Phase) (z : ℝ) : ℝ :=
  linearPart a z + ∑ m ∈ shells, ∑ k ∈ modes m, weight m * mode a m k q z

theorem raw_zero (q : Phase) (z : ℝ) : raw zero q z = G q z := by
  simp [raw, zero, linearPart, G, mode, coefficient, cycle, rate, phaseMode]

theorem raw_smooth (a : Index) {n : ℕ∞ω} :
    ContDiff ℝ n (fun w : Phase × ℝ => raw a w.1 w.2) := by
  unfold raw
  apply ContDiff.add
  · unfold linearPart
    split
    · split <;> fun_prop
    · fun_prop
  · apply ContDiff.sum
    intro m _
    apply ContDiff.sum
    intro k _
    unfold mode
    have hc := cycle_smooth (a.u+a.v) (n := n)
    fun_prop

private theorem mode_deriv (a : Index) (m : ℕ) (k : ℤ × ℤ)
    {u v h : ℝ → ℝ} {t du dv dh : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => mode a m k (u s,v s) (h s))
      (mode a.upU m k (u t,v t) (h t)*du +
        mode a.upV m k (u t,v t) (h t)*dv +
        mode a.upZ m k (u t,v t) (h t)*dh) t := by
  have he := (hh.const_mul (rate m)).exp
  have hangle := (hu.const_mul (k.1:ℝ)).add (hv.const_mul (k.2:ℝ))
  have hc := (cycle_deriv (a.u+a.v) ((k.1:ℝ)*u t+(k.2:ℝ)*v t)).comp t hangle
  convert (he.mul hc).const_mul (coefficient a m k) using 1
  · rfl
  · simp only [mode, coefficient, Index.upU, Index.upV, Index.upZ, pow_succ,
      Function.comp_apply, Pi.add_apply]
    rw [show a.u+1+a.v = a.u+a.v+1 by omega]
    ring_nf

private theorem linearPart_deriv (a : Index) {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s => linearPart a (f s)) (linearPart a.upZ (f t)*d) t := by
  unfold linearPart
  change HasDerivAt (fun s => if a.u+a.v=0 then _ else 0)
    ((if a.u+a.v=0 then _ else 0)*d) t
  split_ifs
  · cases h : a.z with
    | zero => simpa [Index.upZ, h] using hf.sub_const (523/500 : ℝ)
    | succ n =>
      cases n with
      | zero => simpa [Index.upZ, h] using hasDerivAt_const t (1 : ℝ)
      | succ n => simpa [Index.upZ, h] using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

theorem linearPart_upU (a : Index) (z : ℝ) : linearPart a.upU z = 0 := by
  simp [linearPart, Index.upU]

theorem linearPart_upV (a : Index) (z : ℝ) : linearPart a.upV z = 0 := by
  simp [linearPart, Index.upV]

/-- Differentiate any mixed mode sum along any real phase and height curve.
The same identity serves derivatives of arbitrary orders and orders of differentiation. -/
theorem raw_deriv (a : Index) {u v h : ℝ → ℝ} {t du dv dh : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => raw a (u s,v s) (h s))
      (raw a.upU (u t,v t) (h t)*du +
        raw a.upV (u t,v t) (h t)*dv +
        raw a.upZ (u t,v t) (h t)*dh) t := by
  have H := (linearPart_deriv a hh).add (HasDerivAt.fun_sum (u := shells)
    fun m _ => HasDerivAt.fun_sum (u := modes m) fun k _ =>
      (mode_deriv a m k hu hv hh).const_mul (weight m))
  convert H using 1
  · rfl
  · simp only [raw, linearPart_upU, linearPart_upV, zero_add, add_mul, mul_add,
      sum_add_distrib, Finset.sum_mul, mul_assoc]
    ring

/-- On the coordinate directions the formal mode sums are the actual
partials already used by the zero graph and the entropy density. -/
theorem raw_first_coordinates (q : Phase) (z : ℝ) :
    raw eZ q z = vertical q z ∧ raw eU q z = phaseU q z ∧ raw eV q z = phaseV q z := by
  have hC (b : ℝ) : HasDerivAt (fun _ : ℝ => b) 0 0 := hasDerivAt_const (0:ℝ) b
  have hI (b : ℝ) : HasDerivAt (fun t : ℝ => b+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add b
  have hV := raw_deriv zero (hC q.1) (hC q.2) (hI z)
  have hX := raw_deriv zero (hI q.1) (hC q.2) (hC z)
  have hY := raw_deriv zero (hC q.1) (hI q.2) (hC z)
  have hd := (G_smooth (n := 1)).differentiable (by norm_num) (q,z)
  have hZ : HasDerivAt (fun t : ℝ => (q,z+t)) (((0,0):Phase),(1:ℝ)) 0 :=
    ((hC q.1).prodMk (hC q.2)).prodMk (hI z)
  have hX' : HasDerivAt (fun t : ℝ => ((q.1+t,q.2),z)) (((1,0):Phase),(0:ℝ)) 0 :=
    ((hI q.1).prodMk (hC q.2)).prodMk (hC z)
  have hY' : HasDerivAt (fun t : ℝ => ((q.1,q.2+t),z)) (((0,1):Phase),(0:ℝ)) 0 :=
    ((hC q.1).prodMk (hI q.2)).prodMk (hC z)
  have hDZ := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hZ (by simp)
  have hDX := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hX' (by simp)
  have hDY := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hY' (by simp)
  simp only [raw_zero, add_zero, mul_zero, mul_one, zero_add, Prod.mk.eta] at hV hX hY
  have HV := hV.unique hDZ
  have HX := hX.unique hDX
  have HY := hY.unique hDY
  exact ⟨HV,HX,HY⟩

end ABG4.ModalPartialJet
