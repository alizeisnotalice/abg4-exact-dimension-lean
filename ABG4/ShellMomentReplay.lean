module

public import ABG4.FixedCenterReplay

@[expose] public section

namespace ABG4.ShellMomentReplay
open Finset
open ABG4.ModalPartialJet ABG4.Periodic ABG4.RealInterval
  ABG4.DyadicInterval ABG4.FixedCenterReplay

abbrev HorizontalOrder := ℕ × ℕ

/-- The angular sum is independent of the height and the vertical derivative
order. It is shared by every center raw coefficient in the same shell. -/
noncomputable def moment (m : ℕ) (uv : HorizontalOrder) (q : Phase) : ℝ :=
  ∑ k ∈ modes m, ((k.1:ℝ)^uv.1*(k.2:ℝ)^uv.2) *
    cycle (uv.1+uv.2) ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)

def fixedMoment {p : ℕ} (C S : (ℤ × ℤ) → Fixed p) (m : ℕ) (uv : HorizontalOrder) : Fixed p :=
  fixedSum (modes m) fun k =>
    integerScale (k.1^uv.1*k.2^uv.2) (fixedMask (uv.1+uv.2) (C k) (S k))

theorem fixedMoment_sound {p : ℕ} (C S : (ℤ × ℤ) → Fixed p) (m : ℕ) (uv : HorizontalOrder)
    {q : Phase}
    (hCS : ∀ k ∈ modes m, (C k).Has (Real.cos ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) ∧
      (S k).Has (Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2))) :
    (fixedMoment C S m uv).Has (moment m uv q) := by
  unfold fixedMoment moment
  refine fixedSum_sound fun k hk => ?_
  have h := hCS k hk
  simpa only [Int.cast_mul, Int.cast_pow] using
    integerScale_sound (fixedMask_sound (uv.1+uv.2) h.1 h.2) (k.1^uv.1*k.2^uv.2)

/-- The shell factor is independent of the horizontal derivative orders. -/
noncomputable def heightFactor (m n : ℕ) (z : ℝ) : ℝ :=
  (weight m * Real.exp (rate m*z))*rate m^n

def fixedHeightFactor {p : ℕ} (A E R : ℕ → Fixed p) (m n : ℕ) : Fixed p :=
  ((A m).mul (E m)).mul (fixedPow (R m) n)

theorem fixedHeightFactor_sound {p : ℕ} (A E R : ℕ → Fixed p) (m n : ℕ) {z : ℝ}
    (hA : (A m).Has (weight m)) (hE : (E m).Has (Real.exp (rate m*z)))
    (hR : (R m).Has (rate m)) :
    (fixedHeightFactor A E R m n).Has (heightFactor m n z) :=
  Fixed.mul_sound (Fixed.mul_sound hA hE) (fixedPow_sound hR n)

/-- The exact R42 raw jet is a sum of products of two cached shell factors. -/
theorem raw_eq_moment_factorization (a : Index) (q : Phase) (z : ℝ) :
    raw a q z = linearPart a z +
      ∑ m ∈ shells, heightFactor m a.z z*moment m (a.u,a.v) q := by
  unfold raw heightFactor moment
  congr 1
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold mode coefficient
  ring

def fixedJoin {p : ℕ} (Z : Box) (M : ℕ → HorizontalOrder → Fixed p)
    (F : ℕ → ℕ → Fixed p) (a : Index) : Fixed p :=
  (fromBox p (ABG4.JetCellCertificate.linearPartBox a Z)).add
    (fixedSum shells fun m => (F m a.z).mul (M m (a.u,a.v)))

theorem fixedJoin_sound {p : ℕ} {Z : Box} {q : Phase} {z : ℝ} (hz : Z.Has z)
    (M : ℕ → HorizontalOrder → Fixed p) (F : ℕ → ℕ → Fixed p)
    (a : Index)
    (hM : ∀ m ∈ shells, (M m (a.u,a.v)).Has (moment m (a.u,a.v) q))
    (hF : ∀ m ∈ shells, (F m a.z).Has (heightFactor m a.z z)) :
    (fixedJoin Z M F a).Has (raw a q z) := by
  rw [raw_eq_moment_factorization]
  exact Fixed.add_sound (fromBox_sound p (ABG4.JetCellCertificate.linearPartBox_sound a hz))
    (fixedSum_sound fun m hm => Fixed.mul_sound (hF m hm) (hM m hm))

end ABG4.ShellMomentReplay
