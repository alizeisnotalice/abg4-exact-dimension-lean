module

public import ABG4.JetCellCertificate

@[expose] public section
namespace ABG4.FixedCenterReplay
open Finset
open ABG4.RealInterval ABG4.DyadicInterval ABG4.ModalPartialJet ABG4.Periodic

/-- Multiplication by an integer frequency prefactor is exact on the mesh. -/
def integerScale {p : ℕ} (b : ℤ) (I : Fixed p) : Fixed p :=
  if 0 ≤ b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

theorem integerScale_sound {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) (b : ℤ) :
    (integerScale b I).Has ((b:ℝ)*x) := by
  unfold integerScale
  split
  · rename_i hb
    have hb₀ : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    simpa only [Fixed.Has, Int.cast_mul, mul_assoc] using And.intro
      (mul_le_mul_of_nonneg_left h.1 hb₀) (mul_le_mul_of_nonneg_left h.2 hb₀)
  · rename_i hb
    have hb₀ : (b:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb)
    simpa only [Fixed.Has, Int.cast_mul, mul_assoc] using And.intro
      (mul_le_mul_of_nonpos_left h.2 hb₀) (mul_le_mul_of_nonpos_left h.1 hb₀)

/-- Addition of integer endpoints needs no rounding. -/
def fixedSum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fixed p) : Fixed p :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem fixedSum_sound {p : ℕ} {ι : Type*} {s : Finset ι} {f : ι → Fixed p} {x : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Has (x i)) : (fixedSum s f).Has (∑ i ∈ s, x i) := by
  simp only [fixedSum, Fixed.Has, Int.cast_sum, Finset.sum_mul]
  exact ⟨sum_le_sum fun i hi => (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩

def fixedPow {p : ℕ} (I : Fixed p) : ℕ → Fixed p
  | 0 => ⟨denom p,denom p⟩
  | n+1 => (fixedPow I n).mul I

theorem fixedPow_sound {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) (n : ℕ) :
    (fixedPow I n).Has (x^n) := by
  induction n with
  | zero => simp [fixedPow, Fixed.Has]
  | succ n ih =>
    rw [fixedPow,pow_succ]
    exact Fixed.mul_sound ih h

def fixedMask {p : ℕ} (n : ℕ) (C S : Fixed p) : Fixed p :=
  if n%4=0 then C else if n%4=1 then S.neg else if n%4=2 then C.neg else S

theorem fixedMask_sound {p : ℕ} (n : ℕ) {C S : Fixed p} {x : ℝ}
    (hc : C.Has (Real.cos x)) (hs : S.Has (Real.sin x)) :
    (fixedMask n C S).Has (cycle n x) := by
  unfold fixedMask cycle
  split_ifs <;> first | exact hc | exact hs | exact Fixed.neg_sound hc | exact Fixed.neg_sound hs

/-- The inner loop sums exact horizontal integer weights within a shell.
Only three normalized integer products are needed per shell and partial. -/
def centerFixed {p : ℕ} (Z : Box) (E R A : ℕ → Fixed p)
    (C S : (ℤ × ℤ) → Fixed p) (a : Index) : Fixed p :=
  (fromBox p (ABG4.JetCellCertificate.linearPartBox a Z)).add (fixedSum shells fun m =>
    let M := fixedSum (modes m) fun k =>
      integerScale (k.1^a.u*k.2^a.v) (fixedMask (a.u+a.v) (C k) (S k))
    ((A m).mul (E m)).mul ((fixedPow (R m) a.z).mul M))

private theorem raw_factored (a : Index) (q : Phase) (z : ℝ) :
    raw a q z = linearPart a z + ∑ m ∈ shells, ∑ k ∈ modes m,
      (weight m*Real.exp (rate m*z)) *
        (rate m^a.z * ((k.1:ℝ)^a.u*(k.2:ℝ)^a.v *
          cycle (a.u+a.v) ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2))) := by
  unfold raw
  congr 1
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro k _
  unfold mode coefficient
  ring

theorem centerFixed_sound {p : ℕ} {Z : Box} {q : Phase} {z : ℝ} (hz : Z.Has z)
    (E R A : ℕ → Fixed p) (C S : (ℤ × ℤ) → Fixed p)
    (hE : ∀ m ∈ shells, (E m).Has (Real.exp (rate m*z)))
    (hR : ∀ m ∈ shells, (R m).Has (rate m))
    (hA : ∀ m ∈ shells, (A m).Has (weight m))
    (hCS : ∀ m ∈ shells, ∀ k ∈ modes m,
      (C k).Has (Real.cos ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) ∧
      (S k).Has (Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)))
    (a : Index) : (centerFixed Z E R A C S a).Has (raw a q z) := by
  rw [raw_factored]
  unfold centerFixed
  refine Fixed.add_sound (fromBox_sound p (ABG4.JetCellCertificate.linearPartBox_sound a hz))
    (fixedSum_sound fun m hm => ?_)
  simp_rw [← mul_sum]
  apply Fixed.mul_sound (Fixed.mul_sound (hA m hm) (hE m hm))
  apply Fixed.mul_sound (fixedPow_sound (hR m hm) a.z)
  refine fixedSum_sound fun k hk => ?_
  have H := hCS m hm k hk
  simpa only [Int.cast_mul, Int.cast_pow] using
    integerScale_sound (fixedMask_sound (a.u+a.v) H.1 H.2) (k.1^a.u*k.2^a.v)

end ABG4.FixedCenterReplay
