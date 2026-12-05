module

public import ABG4.ResiduePhaseSum
public import ABG4.ShellMomentReplay

@[expose] public section

namespace ABG4.SparseShellMoment
open Finset
open ABG4.ModalPartialJet ABG4.Periodic ABG4.DyadicInterval ABG4.FixedCenterReplay
  ABG4.ShellMomentReplay ABG4.ResiduePhaseSum

def fixedListSum {p : ℕ} (xs : List (Fixed p)) : Fixed p := xs.foldr Fixed.add ⟨0,0⟩

theorem fixedListSum_sound {p : ℕ} {ι : Type*} (L : List ι) {F : ι → Fixed p} {f : ι → ℝ}
    (h : ∀ i ∈ L, (F i).Has (f i)) :
    (fixedListSum (L.map F)).Has ((L.map f).sum) := by
  induction L with
  | nil => simp [fixedListSum, Fixed.Has]
  | cons i L ih =>
    change ((F i).add (fixedListSum (L.map F))).Has (f i+(L.map f).sum)
    exact Fixed.add_sound (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- Exact integer bucket aggregation is followed by at most six interval
lookups for every actual R42 shell and horizontal derivative order. -/
def sparseFixedMoment {p : ℕ} (C S : Residue → Fixed p)
    (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) : Fixed p :=
  let a : Index := ⟨uv.1,uv.2,0⟩
  fixedListSum ((Sparse.shell a m i j).map
    fun r => integerScale r.2 (fixedMask (uv.1+uv.2) (C r.1) (S r.1)))

theorem moment_eq_sparse (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) :
    moment m uv (gridCenter i j) =
      Sparse.maskedSum (uv.1+uv.2) (Sparse.shell ⟨uv.1,uv.2,0⟩ m i j) := by
  rw [← Sparse.maskedTransform_model, Sparse.model_shell]
  erw [maskedTransform_shell ⟨uv.1,uv.2,0⟩ m i j]
  unfold moment
  apply sum_congr rfl
  intro k _
  simp only [horizontalCoefficient, Int.cast_mul, Int.cast_pow]

theorem sparseFixedMoment_sound {p : ℕ} (C S : Residue → Fixed p)
    (m : ℕ) (uv : HorizontalOrder) (i j : ℕ)
    (hCS : ∀ r, (C r).Has (character r).re ∧ (S r).Has (character r).im) :
    (sparseFixedMoment C S m uv i j).Has (moment m uv (gridCenter i j)) := by
  rw [moment_eq_sparse]
  unfold sparseFixedMoment Sparse.maskedSum
  refine fixedListSum_sound _ fun t _ => ?_
  have h := hCS t.1
  simp only [character, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  exact integerScale_sound (fixedMask_sound (uv.1+uv.2) h.1 h.2) t.2

end ABG4.SparseShellMoment
