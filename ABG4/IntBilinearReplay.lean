module

public import ABG4.DyadicInterval

@[expose] public section
namespace ABG4.IntBilinearReplay
open ABG4.DyadicInterval ABG4.RealInterval Finset

structure Bounds where
  lo : ℤ
  hi : ℤ

def Bounds.add (A B : Bounds) : Bounds := ⟨A.lo+B.lo,A.hi+B.hi⟩

def product {p : ℕ} (A B : Fixed p) : Bounds := ⟨productLo A B,productHi A B⟩

def MulCovers {p : ℕ} (A B C : Fixed p) : Prop :=
  C.lo*denom p ≤ (product A B).lo ∧ (product A B).hi ≤ C.hi*denom p

instance {p : ℕ} (A B C : Fixed p) : Decidable (MulCovers A B C) := by
  unfold MulCovers
  infer_instance

theorem product_sound {p : ℕ} {A B : Fixed p} {x y : ℝ} (hx : A.Has x) (hy : B.Has y) :
    ((product A B).lo : ℝ) ≤ (x*y)*(denom p : ℝ)^2 ∧
      (x*y)*(denom p : ℝ)^2 ≤ ((product A B).hi : ℝ) := by
  have hx' : A.raw.Has (x*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hx
  have hy' : B.raw.Has (y*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hy
  have hEq : (x * (denom p : ℝ)) * (y * (denom p : ℝ)) =
      (x*y)*(denom p : ℝ)^2 := by ring
  simpa only [Box.Has, Box.mul, Fixed.raw, product, productLo, productHi,
    Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_intCast, Int.cast_min, Int.cast_max,
    Int.cast_mul, hEq] using Box.mul_sound hx' hy'

theorem mulCovers_sound {p : ℕ} {A B C : Fixed p} {x y : ℝ}
    (h : MulCovers A B C) (hx : A.Has x) (hy : B.Has y) : C.Has (x*y) := by
  have hL : (C.lo:ℝ)*(denom p:ℝ) ≤ ((product A B).lo:ℝ) := by exact_mod_cast h.1
  have hH : ((product A B).hi:ℝ) ≤ (C.hi:ℝ)*(denom p:ℝ) := by exact_mod_cast h.2
  have hp := denom_real_pos p
  have hX := product_sound hx hy
  exact ⟨(mul_le_mul_iff_of_pos_right hp).mp (by simpa only [pow_two, mul_assoc] using hL.trans hX.1),
    (mul_le_mul_iff_of_pos_right hp).mp (by simpa only [pow_two, mul_assoc] using hX.2.trans hH)⟩

/-- Accumulate unrounded scale-square products before the single comparison
with the proposed fixed endpoints. -/
def dot {p : ℕ} {ι : Type*} (L : List ι) (A B : ι → Fixed p) : Bounds :=
  L.foldr (fun i e => (product (A i) (B i)).add e) ⟨0,0⟩

theorem dot_sound {p : ℕ} {ι : Type*} (L : List ι) {A B : ι → Fixed p} {f g : ι → ℝ}
    (hA : ∀ i ∈ L, (A i).Has (f i)) (hB : ∀ i ∈ L, (B i).Has (g i)) :
    ((dot L A B).lo : ℝ) ≤ ((L.map fun i => f i*g i).sum)*(denom p : ℝ)^2 ∧
      ((L.map fun i => f i*g i).sum)*(denom p : ℝ)^2 ≤ ((dot L A B).hi : ℝ) := by
  induction L with
  | nil => simp [dot]
  | cons i rest ih =>
    have hp := product_sound (hA i List.mem_cons_self) (hB i List.mem_cons_self)
    have hd := ih (fun t ht => hA t (List.mem_cons_of_mem i ht))
      (fun t ht => hB t (List.mem_cons_of_mem i ht))
    simpa only [dot, List.foldr_cons, List.map_cons, List.sum_cons, Bounds.add, Int.cast_add,
      add_mul] using And.intro (add_le_add hp.1 hd.1) (add_le_add hp.2 hd.2)

def linearProductSum {p : ℕ} {ι : Type*} (L : List ι) (C : Fixed p)
    (A B : ι → Fixed p) : Bounds :=
  (⟨C.lo*denom p,C.hi*denom p⟩ : Bounds).add (dot L A B)

def SumCovers {p : ℕ} {ι : Type*} (L : List ι) (C O : Fixed p) (A B : ι → Fixed p) : Prop :=
  O.lo*denom p ≤ (linearProductSum L C A B).lo ∧ (linearProductSum L C A B).hi ≤ O.hi*denom p

instance {p : ℕ} {ι : Type*} (L : List ι) (C O : Fixed p) (A B : ι → Fixed p) :
    Decidable (SumCovers L C O A B) := by
  unfold SumCovers
  infer_instance

theorem sumCovers_sound {p : ℕ} {ι : Type*} (L : List ι) {C O : Fixed p}
    {A B : ι → Fixed p} {f g : ι → ℝ} {c : ℝ}
    (ha : ∀ i ∈ L, (A i).Has (f i)) (hb : ∀ i ∈ L, (B i).Has (g i)) (hc : C.Has c)
    (h : SumCovers L C O A B) :
    O.Has (c+(L.map fun i => f i*g i).sum) := by
  have hd := dot_sound L ha hb
  have hD := denom_real_pos p
  have hcL := mul_le_mul_of_nonneg_right hc.1 hD.le
  have hcH := mul_le_mul_of_nonneg_right hc.2 hD.le
  have hLo : (O.lo : ℝ)*(denom p : ℝ) ≤ (C.lo : ℝ)*denom p + ((dot L A B).lo : ℝ) := by
    exact_mod_cast h.1
  have hHi : (C.hi : ℝ)*(denom p : ℝ) + ((dot L A B).hi : ℝ) ≤ (O.hi : ℝ)*denom p := by
    exact_mod_cast h.2
  constructor
  · apply (mul_le_mul_iff_of_pos_right hD).mp
    simpa only [pow_two, add_mul, mul_assoc] using hLo.trans (add_le_add hcL hd.1)
  · apply (mul_le_mul_iff_of_pos_right hD).mp
    simpa only [pow_two, add_mul, mul_assoc] using (add_le_add hcH hd.2).trans hHi

def round {p : ℕ} (I : Bounds) : Fixed p :=
  ⟨I.lo/denom p,ceilQuot I.hi (denom p)⟩

theorem round_covers {p : ℕ} {ι : Type*} (L : List ι) (C : Fixed p) (A B : ι → Fixed p) :
    SumCovers L C (round (linearProductSum L C A B)) A B := by
  exact ⟨Int.ediv_mul_le _ (denom_pos p).ne', le_ceilQuot_mul _ (denom_pos p)⟩

end ABG4.IntBilinearReplay
