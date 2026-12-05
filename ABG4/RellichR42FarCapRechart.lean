module

public import ABG4.RellichR42FarCapWindow

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage Filter Harmonic Metric Set
open scoped NNReal Topology

noncomputable section

def r42RechartBase (c : Ambient 2) (a : ℝ) : Ambient 2 →ᵃ[ℝ] Ambient 2 :=
  (a • LinearMap.id : Ambient 2 →ₗ[ℝ] Ambient 2).toAffineMap + AffineMap.const ℝ (Ambient 2) c

private theorem r42RechartBase_apply (c : Ambient 2) (a : ℝ) (x : Ambient 2) :
    r42RechartBase c a x = c+a • x := by simp [r42RechartBase, add_comm]

def r42RechartAffine (P : CapProfile) (c : Ambient 2) (a d : ℝ)
    (i : Fin P.cellCount) : Ambient 2 →ᵃ[ℝ] ℝ :=
  a⁻¹ • ((P.affineHeight i).comp (r42RechartBase c a) - AffineMap.const ℝ (Ambient 2) d)

private theorem r42RechartAffine_apply (P : CapProfile) (c : Ambient 2) (a d : ℝ)
    (i : Fin P.cellCount) (x : Ambient 2) :
    r42RechartAffine P c a d i x = a⁻¹*((P.affineHeight i) (c+a • x)-d) := by
  simp [r42RechartAffine,r42RechartBase_apply,smul_eq_mul]

private theorem r42RechartAffine_linear (P : CapProfile) (c : Ambient 2) {a : ℝ} (ha : a ≠ 0)
    (d : ℝ) (i : Fin P.cellCount) :
    (r42RechartAffine P c a d i).linear = (P.affineHeight i).linear := by
  ext x
  conv_lhs => rw [show x = x -ᵥ (0:Ambient 2) by simp]
  rw [AffineMap.linear_apply_vsub, r42RechartAffine_apply, r42RechartAffine_apply]
  change a⁻¹*((P.affineHeight i) (c+a • x)-d)-a⁻¹*((P.affineHeight i) (c+a • (0:Ambient 2))-d) = _
  simp only [smul_zero,add_zero,← mul_sub,sub_sub_sub_cancel_right]
  rw [show (P.affineHeight i) (c+a • x) - (P.affineHeight i) c =
      (P.affineHeight i).linear (a • x) from by
    rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub]
    congr 1
    simp [vsub_eq_sub,add_comm c]]
  rw [map_smul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ ha,one_mul]

def r42RechartIndex (P : CapProfile) :
    Fin (P.cellCount+P.cellCount) ≃ Fin P.cellCount ⊕ Fin P.cellCount := finSumFinEquiv.symm

def r42RechartCellAt (P : CapProfile) (c : Ambient 2) (a d : ℝ) :
    (Fin P.cellCount ⊕ Fin P.cellCount) → Set (Ambient 2)
  | .inl i => (r42RechartBase c a) ⁻¹' P.cell i ∩ (r42RechartAffine P c a d i) ⁻¹' Iic 0
  | .inr i => (r42RechartBase c a) ⁻¹' P.cell i ∩ (r42RechartAffine P c a d i) ⁻¹' Ici 0

def r42RechartMarkAt (P : CapProfile) (c : Ambient 2) (a d : ℝ) :
    (Fin P.cellCount ⊕ Fin P.cellCount) → Ambient 2 →ᵃ[ℝ] ℝ
  | .inl i => r42RechartAffine P c a d i
  | .inr _ => AffineMap.const ℝ (Ambient 2) 0

theorem r42RechartMarkAt_eq_min (P : CapProfile) (c : Ambient 2) (a d : ℝ)
    {i : Fin P.cellCount ⊕ Fin P.cellCount} {x : Ambient 2} (hx : x ∈ r42RechartCellAt P c a d i) :
    r42RechartMarkAt P c a d i x = min (a⁻¹ * (P.height (c+a • x)-d)) 0 := by
  rcases i with i | i
  · have h := P.height_eq hx.1
    rw [r42RechartBase_apply] at h
    change r42RechartAffine P c a d i x = _
    rw [h, ← r42RechartAffine_apply]
    exact (min_eq_left hx.2).symm
  · have h := P.height_eq hx.1
    rw [r42RechartBase_apply] at h
    change (0:ℝ) = _
    rw [h, ← r42RechartAffine_apply]
    exact (min_eq_right hx.2).symm

/-- Recenter and rescale a finite physical marked graph, clipping only
above the artificial zero height. The original and zero affine marks
partition each closed cell by a closed half-space. -/
def r42FarRechartedProfile (P : CapProfile) (c : Ambient 2) (a d : ℝ) : CapProfile where
  cellCount := P.cellCount+P.cellCount
  cell i := r42RechartCellAt P c a d (r42RechartIndex P i)
  affineHeight i := r42RechartMarkAt P c a d (r42RechartIndex P i)
  closedCell i := by
    rcases r42RechartIndex P i with j | j
    · exact ((P.closedCell j).preimage (r42RechartBase c a).continuous_of_finiteDimensional).inter
        (isClosed_Iic.preimage (r42RechartAffine P c a d j).continuous_of_finiteDimensional)
    · exact ((P.closedCell j).preimage (r42RechartBase c a).continuous_of_finiteDimensional).inter
        (isClosed_Ici.preimage (r42RechartAffine P c a d j).continuous_of_finiteDimensional)
  covers := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i,hi⟩ := P.exists_cell (r42RechartBase c a x)
    by_cases h : r42RechartAffine P c a d i x ≤ 0
    · refine mem_iUnion.mpr ⟨(r42RechartIndex P).symm (Sum.inl i), ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨hi,h⟩
    · refine mem_iUnion.mpr ⟨(r42RechartIndex P).symm (Sum.inr i), ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨hi,(lt_of_not_ge h).le⟩
  agree _ _ _ hi hj := (r42RechartMarkAt_eq_min P c a d hi).trans (r42RechartMarkAt_eq_min P c a d hj).symm
  downward _ _ hx := (r42RechartMarkAt_eq_min P c a d hx).trans_le (min_le_right _ _)

theorem r42FarRechartedProfile_height (P : CapProfile) (c : Ambient 2) (a d : ℝ) (x : Ambient 2) :
    (r42FarRechartedProfile P c a d).height x = min (a⁻¹*(P.height (c+a • x)-d)) 0 := by
  obtain ⟨i,hi⟩ := (r42FarRechartedProfile P c a d).exists_cell x
  rw [(r42FarRechartedProfile P c a d).height_eq hi]
  exact r42RechartMarkAt_eq_min P c a d hi

theorem r42FarRechartedProfile_mark_norm (P : CapProfile) (c : Ambient 2) {a : ℝ} (ha : a ≠ 0) (d : ℝ)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1) :
    ∀ i, ‖((r42FarRechartedProfile P c a d).affineHeight i).linear.toContinuousLinearMap‖ ≤ 1 := by
  intro i
  change ‖(r42RechartMarkAt P c a d (r42RechartIndex P i)).linear.toContinuousLinearMap‖ ≤ 1
  rcases r42RechartIndex P i with i | i
  · change ‖(r42RechartAffine P c a d i).linear.toContinuousLinearMap‖ ≤ 1
    rw [r42RechartAffine_linear P c ha d i]
    exact hSlope i
  · change ‖(0 : Ambient 2 →L[ℝ] ℝ)‖ ≤ 1
    simp

theorem r42FarRechartedProfile_lipschitz (P : CapProfile) (c : Ambient 2) {a : ℝ} (ha : 0 < a) (d : ℝ)
    (hLip : LipschitzWith 1 P.height) :
    LipschitzWith 1 (r42FarRechartedProfile P c a d).height := by
  have hScaled : LipschitzWith 1 (fun x ↦ a⁻¹*(P.height (c+a • x)-d)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hLip.dist_le_mul (c+a • x) (c+a • y)
    have he : dist (c+a • x) (c+a • y) = a*dist x y := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
        norm_smul, Real.norm_of_nonneg ha.le, ← dist_eq_norm]
    rw [NNReal.coe_one, one_mul, he, Real.dist_eq] at h
    rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr ha),
      NNReal.coe_one, one_mul]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul])
  rw [show (r42FarRechartedProfile P c a d).height = _ from funext (r42FarRechartedProfile_height P c a d)]
  exact hScaled.min_const 0

#print axioms r42FarRechartedProfile_height
#print axioms r42FarRechartedProfile_mark_norm
#print axioms r42FarRechartedProfile_lipschitz

end

end ABG4.Periodic
