module

public import ABG4.RellichWedgeBarrier
public import Mathlib.Tactic

@[expose] public section

namespace ABG4.Rellich

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A rigid half-space chart with real direction the unit normal and axial
direction a prescribed unit vector tangent to the boundary plane. -/
theorem exists_centered_halfspace_chart_along_axis [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (n v c : E) (hn : n ≠ 0) (hv : ‖v‖ = 1)
    (hnv : ⟪n, v⟫_ℝ = 0) :
    ∃ e : WedgePoint ≃ᵃⁱ[ℝ] E, e 0 = c ∧
      (∀ t : ℝ, e (WithLp.toLp 2 ((t : ℂ), (0 : ℝ))) = c + t • (‖n‖⁻¹ • n)) ∧
      (∀ t : ℝ, e (WithLp.toLp 2 ((0 : ℂ), t)) = c + t • v) ∧
      ∀ x : WedgePoint, ⟪n, e x - c⟫_ℝ = ‖n‖ * x.fst.re ∧
        (0 < ⟪n, e x - c⟫_ℝ ↔ 0 < x.fst.re) ∧
        (‖x.fst‖ * Real.cos (Real.pi / 2) = x.fst.re ↔ ⟪n, e x - c⟫_ℝ = 0) := by
  classical
  let a := ‖n‖⁻¹ • n
  have hnpos := norm_pos_iff.mpr hn
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, hnpos.ne']
  have hav : ⟪a, v⟫_ℝ = 0 := by simp [a, real_inner_smul_left, hnv]
  have hva : ⟪v, a⟫_ℝ = 0 := by rwa [real_inner_comm]
  let I := Fin 2 ⊕ Unit
  let S : Set I := {Sum.inl 0, Sum.inr ()}
  let w : I → E := Sum.elim ![a, 0] (fun _ => v)
  have hw : Orthonormal ℝ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [S, mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [S, w, ha, hv, hav, hva]
  have hcard : Module.finrank ℝ E = Fintype.card I := by simp [I, hdim]
  obtain ⟨target, htarget⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  let source : OrthonormalBasis I ℝ WedgePoint :=
    Complex.orthonormalBasisOneI.prod (OrthonormalBasis.singleton Unit ℝ)
  let p : WedgePoint := WithLp.toLp 2 ((1 : ℂ), (0 : ℝ))
  let q : WedgePoint := WithLp.toLp 2 ((0 : ℂ), (1 : ℝ))
  have hsourceReal : source (.inl 0) = p := by
    calc
      source (.inl 0) = WithLp.toLp 2 (Complex.orthonormalBasisOneI 0, (0 : ℝ)) :=
        OrthonormalBasis.prod_apply Complex.orthonormalBasisOneI (OrthonormalBasis.singleton Unit ℝ) _
      _ = p := by simp [p]
  have hsourceAxis : source (.inr ()) = q := by
    calc
      source (.inr ()) = WithLp.toLp 2 ((0 : ℂ), OrthonormalBasis.singleton Unit ℝ ()) :=
        OrthonormalBasis.prod_apply Complex.orthonormalBasisOneI (OrthonormalBasis.singleton Unit ℝ) _
      _ = q := by simp [q]
  let f := source.equiv target (.refl I)
  have hfp : f p = a := by
    rw [← hsourceReal]
    change source.equiv target (.refl I) (source (.inl 0)) = a
    rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    exact htarget (.inl 0) (by simp [S])
  have hfq : f q = v := by
    rw [← hsourceAxis]
    change source.equiv target (.refl I) (source (.inr ())) = v
    rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    exact htarget (.inr ()) (by simp [S])
  let e := f.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ c)
  have he (x : WedgePoint) : e x = f x + c := rfl
  have hreal (t : ℝ) : WithLp.toLp 2 ((t : ℂ), (0 : ℝ)) = t • p := by
    apply WithLp.ofLp_injective
    simp [p, Complex.real_smul]
  have haxis (t : ℝ) : WithLp.toLp 2 ((0 : ℂ), t) = t • q := by
    apply WithLp.ofLp_injective
    simp [q, smul_eq_mul]
  refine ⟨e, by rw [he, map_zero, zero_add], ?_, ?_, fun x => ?_⟩
  · intro t
    rw [he, hreal, map_smul, hfp, add_comm]
  · intro t
    rw [he, haxis, map_smul, hfq, add_comm]
  have hx : ⟪a, f x⟫_ℝ = x.fst.re := by
    rw [← hfp, f.inner_map_map]
    simp [p, WithLp.prod_inner_apply, real_inner_eq_re_inner ℂ]
  have hn' : n = ‖n‖ • a := (smul_inv_smul₀ hnpos.ne' _).symm
  have hnx : ⟪n, e x - c⟫_ℝ = ‖n‖ * x.fst.re := by
    rw [he, add_sub_cancel_right]
    calc
      ⟪n, f x⟫_ℝ = ⟪‖n‖ • a, f x⟫_ℝ := congrArg (fun y => ⟪y, f x⟫_ℝ) hn'
      _ = _ := by rw [real_inner_smul_left, hx]
  refine ⟨hnx, by rw [hnx, mul_pos_iff_of_pos_left hnpos], ?_⟩
  simp [hnx, Real.cos_pi_div_two, hnpos.ne', eq_comm]

end ABG4.Rellich
