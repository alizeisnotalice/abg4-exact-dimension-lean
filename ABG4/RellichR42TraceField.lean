module

public import ABG4.RellichR42Interpolation

@[expose] public section

namespace ABG4.Rellich

open ABG4.FacetSlopes ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic Set
open scoped ContDiff

noncomputable section

private abbrev capField (q : Ambient 2 × ℝ) : ℝ := field q.1 q.2

private def verticalUnit : Ambient 2 × ℝ := (0, 1)

private theorem verticalUnit_norm : ‖verticalUnit‖ = 1 := by
  simp [verticalUnit, Prod.norm_def]

private theorem field_fderiv_vertical (x : Ambient 2) (z : ℝ) :
    fderiv ℝ capField (x,z) verticalUnit = fieldVertical x z := by
  have hline : HasDerivAt (fun t : ℝ ↦ (x,t)) verticalUnit z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  exact (((field_contDiff.differentiable (by norm_num) (x,z)).hasFDerivAt.comp_hasDerivAt z
    hline).unique (field_vertical x z))

private theorem field_vertical_abs_le (x : Ambient 2) {z : ℝ} (hz : -2 * epsilon ≤ z) :
    |fieldVertical x z| ≤ 151 := by
  let R := fun t : ℝ ↦ scaledG x t - t
  have hR : HasDerivAt R (ABG4.Periodic.vertical (scaledPhase x) (z/epsilon+2) - 1) z :=
    (scaledG_vertical x z).sub (hasDerivAt_id z)
  have hr := (scaledRemainder_line_bounds (x,z) verticalUnit hz).1
  have hrewrite : (fun t : ℝ ↦ scaledRemainder ((x,z) + t • verticalUnit)) =
      fun t : ℝ ↦ R (z + t) := by
    funext t
    simp [scaledRemainder, verticalUnit, R]
  have hR' : HasDerivAt R (ABG4.Periodic.vertical (scaledPhase x) (z/epsilon+2) - 1) (z + id 0) := by
    simpa only [id_eq, add_zero] using hR
  have hd := hR'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add z)
  have hder :
      deriv (fun t : ℝ ↦ R (z+t)) 0 =
        ABG4.Periodic.vertical (scaledPhase x) (z/epsilon+2) - 1 := by
    simpa [Function.comp_def] using hd.deriv
  rw [hrewrite, hder, verticalUnit_norm, mul_one] at hr
  have hV : fieldVertical x z =
      1 + cutoff x * (ABG4.Periodic.vertical (scaledPhase x) (z/epsilon+2) - 1) := by
    unfold fieldVertical
    ring
  have hc := cutoff_bounds x
  rw [hV]
  calc
    _ ≤ |(1 : ℝ)| + |cutoff x * (ABG4.Periodic.vertical (scaledPhase x) (z/epsilon+2) - 1)| :=
      abs_add_le _ _
    _ ≤ 1 + 1 * 150 := by
      rw [abs_one, abs_mul, abs_of_nonneg hc.1]
      exact add_le_add_right (mul_le_mul hc.2 hr (abs_nonneg _) zero_le_one) _
    _ = _ := by norm_num

private theorem capField_second_vertical_le (q : Ambient 2 × ℝ) (hq : -2 * epsilon ≤ q.2) :
    ‖fderiv ℝ (fderiv ℝ capField) q verticalUnit‖ ≤ (2 : ℝ)^10 / epsilon := by
  let C : ℝ := (2 : ℝ)^9 / epsilon
  have hC : 0 ≤ C := div_nonneg (by norm_num) epsilon_pos.le
  let B := fderiv ℝ (fderiv ℝ capField) q
  have hD (v : Ambient 2 × ℝ) : |B v v| ≤ C * ‖v‖^2 := by
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      using r42_field_hessian_bound q v hq
  have hSym (v w : Ambient 2 × ℝ) : B v w = B w v := by
    have hs := field_contDiff.contDiffAt.isSymmSndFDerivAt (x := q) (by simp)
    exact hs.eq _ _
  have hunit (u : Ambient 2 × ℝ) (hu : ‖u‖ = 1) : |B verticalUnit u| ≤ 2 * C := by
    have hn₁ : ‖verticalUnit + u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [verticalUnit_norm, hu]; norm_num)
    have hn₂ : ‖verticalUnit - u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [verticalUnit_norm, hu]; norm_num)
    have hb₁ := (hD (verticalUnit + u)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn₁ 2) hC)
    have hb₂ := (hD (verticalUnit - u)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn₂ 2) hC)
    have he :
        B (verticalUnit + u) (verticalUnit + u) - B (verticalUnit - u) (verticalUnit - u) =
          4 * B verticalUnit u := by
      simp only [map_add, map_sub, add_apply, sub_apply, hSym u verticalUnit]
      ring
    have hm := abs_sub (B (verticalUnit + u) (verticalUnit + u))
      (B (verticalUnit - u) (verticalUnit - u))
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hm
    linarith only [hm, hb₁, hb₂]
  have hB : ‖B verticalUnit‖ ≤ 2 * C := by
    apply opNorm_le_bound _ (mul_nonneg (by norm_num) hC)
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hp := norm_pos_iff.mpr hw
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have he : w = ‖w‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have hc := mul_le_mul_of_nonneg_left (hunit u hu) hp.le
    rw [he, map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hp]
    rw [← he]
    exact hc.trans_eq (mul_comm _ _)
  change ‖B verticalUnit‖ ≤ _
  convert hB using 1
  dsimp only [C]
  ring

theorem r42_field_fderiv_vertical_lipschitz (x : Ambient 2) {a b : ℝ}
    (ha : -2 * epsilon ≤ a) (hb : -2 * epsilon ≤ b) :
    ‖fderiv ℝ (fun s : Ambient 2 × ℝ ↦ field s.1 s.2) (x,b) - fderiv ℝ (fun s : Ambient 2 × ℝ ↦ field s.1 s.2) (x,a)‖ ≤
      ((2 : ℝ)^10 / epsilon) * |b - a| := by
  let f : ℝ → (Ambient 2 × ℝ) →L[ℝ] ℝ := fun z ↦ fderiv ℝ capField (x,z)
  have hd (z : ℝ) : HasDerivAt f (fderiv ℝ (fderiv ℝ capField) (x,z) verticalUnit) z := by
    have hL : HasDerivAt (fun t : ℝ ↦ (x,t)) verticalUnit z :=
      (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
    exact (((field_contDiff.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) (x,z)).hasFDerivAt.comp_hasDerivAt z hL)
  have hSub : uIcc a b ⊆ Ici (-2 * epsilon) := by
    intro z hz
    exact (le_min ha hb).trans hz.1
  have hbound (z : ℝ) (hz : z ∈ uIcc a b) : ‖fderiv ℝ f z‖ ≤ (2 : ℝ)^10 / epsilon := by
    rw [← norm_deriv_eq_norm_fderiv, (hd z).deriv]
    exact capField_second_vertical_le (x,z) (hSub hz)
  have hh := (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hd z).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  simpa only [f, Real.norm_eq_abs] using hh

theorem r42_field_value_vertical_lipschitz (x : Ambient 2) {a b : ℝ}
    (ha : -2 * epsilon ≤ a) (hb : -2 * epsilon ≤ b) :
    |field x b - field x a| ≤ 151 * |b - a| := by
  have hSub : uIcc a b ⊆ Ici (-2 * epsilon) := by
    intro z hz
    exact (le_min ha hb).trans hz.1
  have hbound (z : ℝ) (hz : z ∈ uIcc a b) : ‖fderiv ℝ (field x) z‖ ≤ 151 := by
    rw [← norm_deriv_eq_norm_fderiv, (field_vertical x z).deriv, Real.norm_eq_abs]
    exact field_vertical_abs_le x (hSub hz)
  have hh := (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (field_vertical x z).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hh

private theorem field_graph_chain {P : Ambient 2 → ℝ} {x : Ambient 2}
    (hp : DifferentiableAt ℝ P x) :
    HasFDerivAt (fun q ↦ field q (P q))
      ((fderiv ℝ capField (x,P x)).comp ((ContinuousLinearMap.id ℝ (Ambient 2)).prod
        (fderiv ℝ P x))) x := by
  exact ((field_contDiff.differentiable (by norm_num) (x, P x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hp.hasFDerivAt))

/-- Vertical transport of the tapered field from its smooth zero to an
arbitrary differentiable graph in the physical cap. -/
theorem r42_field_trace_transport {T : ABG4.Periodic.Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) {P : Ambient 2 → ℝ} {x : Ambient 2}
    (hp : DifferentiableAt ℝ P x) (hDepth : -2 * epsilon ≤ P x)
    (hL : ‖fderiv ℝ (taperRoot d) x‖ ≤ 1) :
    let r := taperRoot d
    let F := fun y ↦ field y (P y)
    |F x| ≤ 151 * |P x - r x| ∧ DifferentiableAt ℝ F x ∧
      ‖fderiv ℝ F x‖ ≤ 151 * ‖fderiv ℝ P x - fderiv ℝ r x‖ +
        ((2 : ℝ)^10 / epsilon) * |P x - r x| := by
  let r := taperRoot d
  let F := fun y ↦ field y (P y)
  let F₀ := fun y ↦ field y (r y)
  let Dp := fderiv ℝ P x
  let Dr := fderiv ℝ r x
  let Hp := fderiv ℝ capField (x,P x)
  let Hr := fderiv ℝ capField (x,r x)
  let Lp := (ContinuousLinearMap.id ℝ (Ambient 2)).prod Dp
  let Lr := (ContinuousLinearMap.id ℝ (Ambient 2)).prod Dr
  have hF₀ : F₀ = fun _ ↦ 0 := funext fun y ↦ (taperRoot_spec d y).2
  have hg := field_graph_chain hp
  have hg₀ := field_graph_chain ((taperRoot_contDiff d hT).differentiable (by norm_num) x)
  have hh₀ : Hr.comp Lr = 0 := by
    have hEq : HasFDerivAt F₀ (Hr.comp Lr) x := hg₀
    rw [← hEq.fderiv, hF₀]
    simp
  have hrDepth := (taperRoot_depth d x).1
  have hVal := r42_field_value_vertical_lipschitz x hrDepth hDepth
  have hDer := r42_field_fderiv_vertical_lipschitz x hrDepth hDepth
  have hVert : |Hp verticalUnit| ≤ 151 := by
    change |fderiv ℝ capField (x,P x) verticalUnit| ≤ _
    rw [field_fderiv_vertical]
    exact field_vertical_abs_le x hDepth
  have hLr : ‖Lr‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    apply norm_prod_le_iff.mpr
    refine ⟨le_rfl, ?_⟩
    change ‖Dr y‖ ≤ ‖y‖
    exact (Dr.le_opNorm y).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))
  have hExp :
      Hp.comp Lp - Hr.comp Lr =
        (Hp verticalUnit) • (Dp - Dr) + (Hp - Hr).comp Lr := by
    ext y
    have hy : Lp y = Lr y + (Dp y - Dr y) • verticalUnit := by
      dsimp only [Lp, Lr, verticalUnit]
      ext <;> simp
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hy, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  change |F x| ≤ _ ∧ DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ _
  refine ⟨?_, hg.differentiableAt, ?_⟩
  · change |field x (P x)| ≤ 151 * |P x - r x|
    change |field x (P x) - field x (r x)| ≤ 151 * |P x - r x| at hVal
    rw [show field x (r x) = 0 from congrFun hF₀ x, sub_zero] at hVal
    exact hVal
  · have hEq : HasFDerivAt F (Hp.comp Lp) x := hg
    rw [hEq.fderiv, ← sub_zero (Hp.comp Lp), ← hh₀, hExp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    apply add_le_add (mul_le_mul_of_nonneg_right hVert (norm_nonneg _))
    exact ((Hp - Hr).opNorm_comp_le Lr).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hLr).trans hDer)

#print axioms r42_field_trace_transport

#print axioms r42_field_fderiv_vertical_lipschitz
#print axioms r42_field_value_vertical_lipschitz

end
end ABG4.Rellich
