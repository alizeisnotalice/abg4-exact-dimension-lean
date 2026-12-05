module

public import ABG4.RellichR42FarCapRechart
public import ABG4.RellichR42FarSimilarity

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Harmonic MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

theorem r42_far_similarity_dist (b : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) (x y : Space) :
    dist (exitSimilarity b ha L x) (exitSimilarity b ha L y) = a*dist x y := by
  simp only [exitSimilarity_apply, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg ha.le, ← map_sub, L.norm_map]

private theorem r42_far_cart_horizontal (w : Phase × ℝ) :
    dropLast (rellichCartesianPoint w) = rellichHorizontalPoint w.1 := by
  ext i
  fin_cases i <;> rfl

private theorem r42_far_cart_height (w : Phase × ℝ) :
    planarHeight (rellichCartesianPoint w) = w.2 := rfl

private theorem r42_far_dropLast_add (x y : Space) :
    dropLast (x+y) = dropLast x+dropLast y := by ext i; rfl

private theorem r42_far_dropLast_sub (x y : Space) :
    dropLast (x-y) = dropLast x-dropLast y := by ext i; rfl

private theorem r42_far_dropLast_smul (a : ℝ) (x : Space) :
    dropLast (a • x) = a • dropLast x := by ext i; rfl

private theorem r42_far_height_add (x y : Space) : planarHeight (x+y) = planarHeight x+planarHeight y := rfl
private theorem r42_far_height_sub (x y : Space) : planarHeight (x-y) = planarHeight x-planarHeight y := rfl
private theorem r42_far_height_smul (a : ℝ) (x : Space) : planarHeight (a • x) = a*planarHeight x := rfl

private theorem r42_far_center_chart_height {A : Set Space} (hA : IsOpen A)
    {z : Space} (hz : z ∈ frontier A)
    {a : ℝ} {F : Space ≃ₜ Space} {P : CapProfile} (ha : 0 < a)
    (hGraph : ∀ x ∈ ball z a, x ∈ A ↔
      P.height (dropLast (F.symm x)) < planarHeight (F.symm x)) :
    planarHeight (F.symm z) = P.height (dropLast (F.symm z)) := by
  have hZ := mem_ball_self ha (x := z)
  have hzN : z ∉ A := fun h ↦ hz.2 (hA.interior_eq.symm ▸ h)
  apply le_antisymm (le_of_not_gt (fun h ↦ hzN ((hGraph z hZ).2 h)))
  have hLocal : z ∈ frontier (A ∩ ball z a) ∩ ball z a := by
    rw [frontier_inter_open_inter isOpen_ball]
    exact ⟨hz,hZ⟩
  have hSub : A ∩ ball z a ⊆ {x | P.height (dropLast (F.symm x)) ≤ planarHeight (F.symm x)} :=
    fun x hx ↦ ((hGraph x hx.2).1 hx.1).le
  have hClosed : IsClosed {x : Space | P.height (dropLast (F.symm x)) ≤ planarHeight (F.symm x)} :=
    isClosed_le (P.continuous_height.comp ((continuous_dropLast 2).comp F.symm.continuous))
      (continuous_planarHeight.comp F.symm.continuous)
  exact closure_minimal hSub hClosed hLocal.1.1

/-- Recenter the exact old marked graph to the common cap chart of width
1/16. The physical cap of radius 2^-12 becomes the chart cap of radius
1/128. The larger value cap of radius 2^-9 becomes radius 1/16. -/
theorem r42_far_cap_shape_of_old_marked_chart
    {A : Set Space} (hA : IsOpen A) {z : Space} (hz : z ∈ frontier A)
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (o : Space) {b : ℝ} (hb : 0 < b) (L : Space ≃ₗᵢ[ℝ] Space)
    (hGraph : ∀ x ∈ ball z (1/160), x ∈ A ↔
      P.height (dropLast ((exitSimilarity o hb L).symm x)) <
        planarHeight ((exitSimilarity o hb L).symm x)) :
    ∃ o' : Space, ∃ P' : CapProfile, ∃ O : Set (Phase × ℝ),
      let F := exitSimilarity o' (show 0 < (1/32:ℝ) by norm_num) L
      F r42FarCapCenter = z ∧ IsOpen O ∧
      LipschitzWith 1 P'.height ∧
      (∀ i, ‖(P'.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1) ∧
      rellichGraphCap (P'.height ∘ rellichHorizontalPoint) (1/16) (1/128) ⊆ O ∧
      rellichCartesianPoint ⁻¹' ball r42FarCapCenter (1/128) ⊆ O ∧
      ∀ w ∈ O, rellichCartesianPoint w ∈ F ⁻¹' A ↔ P'.height (rellichHorizontalPoint w.1) < w.2 := by
  let F₀ := exitSimilarity o hb L
  let c := r42FarCapCenter
  let q := F₀.symm z
  let a : ℝ := (1/32)/b
  have ha : 0 < a := by dsimp [a]; positivity
  let d := planarHeight q-a*planarHeight c
  let k := dropLast q-a • dropLast c
  let o' := z-(1/32:ℝ) • L c
  let F := exitSimilarity o' (show 0 < (1/32:ℝ) by norm_num) L
  let P' := r42FarRechartedProfile P k a d
  have hFcenter : F c = z := by
    change z-(1/32:ℝ) • L c+(1/32:ℝ) • L c = z
    abel
  have hFy (y : Space) : F₀.symm (F y) = q+a • (y-c) := by
    apply F₀.injective
    rw [F₀.apply_symm_apply]
    have hzEq : F₀ q = z := F₀.apply_symm_apply z
    change o+b • L q = z at hzEq
    change z-(1/32:ℝ) • L c+(1/32:ℝ) • L y = o+b • L (q+a • (y-c))
    have ba : b*a = (1/32:ℝ) := by dsimp [a]; field_simp
    rw [map_add, map_smul, smul_add, smul_smul, ba, ← hzEq, map_sub, smul_sub]
    abel
  have hzHeight := r42_far_center_chart_height hA hz (F := F₀) (by norm_num) hGraph
  change planarHeight q = P.height (dropLast q) at hzHeight
  have hcHor : dropLast c = rellichHorizontalPoint (1/32,1/32) := by
    change dropLast (rellichCartesianPoint _) = _
    rw [r42_far_cart_horizontal]
  have hcZ : planarHeight c = -(1/16:ℝ) := rfl
  let h (x : Ambient 2) := a⁻¹*(P.height (k+a • x)-d)
  have hHeight (x : Ambient 2) : |h x + 1/16| ≤ dist x (dropLast c) := by
    have he : k+a • x = dropLast q+a • (x-dropLast c) := by dsimp [k]; rw [smul_sub]; abel
    have hDist : dist (k+a • x) (dropLast q) = a*dist x (dropLast c) := by
      rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le, ← dist_eq_norm]
    have hL := hLip.dist_le_mul (k+a • x) (dropLast q)
    simp only [NNReal.coe_one, one_mul, hDist, Real.dist_eq] at hL
    have hEq : h x+1/16 = a⁻¹*(P.height (k+a • x)-P.height (dropLast q)) := by
      dsimp [h,d]
      rw [hcZ,hzHeight]
      field_simp
      ring
    rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr ha.le)).trans_eq (by
      rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul])
  let O : Set (Phase × ℝ) := rellichCartesianPoint ⁻¹' ball c (1/8) ∩
    {w | dist (rellichHorizontalPoint w.1) (dropLast c) < 1/16}
  have hO : IsOpen O := (isOpen_ball.preimage contDiff_rellichCartesianPoint.continuous).inter
    (isOpen_lt ((rellichHorizontalPoint.continuous.comp continuous_fst).dist continuous_const) continuous_const)
  have hLocalHeight (x : Ambient 2) (hx : dist x (dropLast c) < 1/16) : P'.height x = h x := by
    rw [r42FarRechartedProfile_height]
    exact min_eq_left (by linarith only [(abs_le.mp (hHeight x)).2, hx])
  refine ⟨o',P',O,hFcenter,hO,r42FarRechartedProfile_lipschitz P k ha d hLip,
    r42FarRechartedProfile_mark_norm P k ha.ne' d hSlope,?_,?_,?_⟩
  · intro w hw
    have hp0 : |w.1.1 - 1/32| ≤ (1:ℝ)/32 := abs_le.mpr
      ⟨by linarith only [hw.1.1.1],by linarith only [hw.1.2.1]⟩
    have hp1 : |w.1.2 - 1/32| ≤ (1:ℝ)/32 := abs_le.mpr
      ⟨by linarith only [hw.1.1.2],by linarith only [hw.1.2.2]⟩
    have hS0 := pow_le_pow_left₀ (abs_nonneg _) hp0 2
    have hS1 := pow_le_pow_left₀ (abs_nonneg _) hp1 2
    simp only [sq_abs] at hS0 hS1
    have hp : dist (rellichHorizontalPoint w.1) (dropLast c) < 1/16 := by
      rw [hcHor,dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      change (w.1.1-1/32)^2+(w.1.2-1/32)^2 < (1/16:ℝ)^2
      norm_num at hS0 hS1 ⊢
      linarith
    have hzLow := hw.2.1
    change P'.height (rellichHorizontalPoint w.1) ≤ w.2 at hzLow
    rw [hLocalHeight _ hp] at hzLow
    have hdLow := (abs_le.mp (hHeight (rellichHorizontalPoint w.1))).1
    have hzHigh := hw.2.2
    have hZabs : |w.2+1/16| ≤ (9:ℝ)/128 := abs_le.mpr
      ⟨by linarith only [hzLow,hdLow,hp],by linarith only [hzHigh]⟩
    have hZsq := pow_le_pow_left₀ (abs_nonneg _) hZabs 2
    rw [sq_abs] at hZsq
    refine ⟨?_,hp⟩
    rw [mem_preimage,mem_ball,dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (w.1.1-1/32)^2+(w.1.2-1/32)^2+(w.2- -(1/16:ℝ))^2 < (1/8:ℝ)^2
    norm_num at hS0 hS1 hZsq ⊢
    nlinarith only [hS0,hS1,hZsq]
  · intro w hw
    have hy : rellichCartesianPoint w ∈ ball c (1/128) := hw
    refine ⟨ball_subset_ball (by norm_num) hy, ?_⟩
    change dist (rellichHorizontalPoint w.1) (dropLast c) < 1 / 16
    rw [← r42_far_cart_horizontal, dist_eq_norm, ← r42_far_dropLast_sub]
    have h := r42Horizontal_norm_le (rellichCartesianPoint w-c)
    have he : r42Horizontal (rellichCartesianPoint w-c) = dropLast (rellichCartesianPoint w-c) := by
      ext i
      fin_cases i <;> rfl
    rw [he] at h
    have hy' := mem_ball.mp hy
    rw [dist_eq_norm] at hy'
    exact h.trans_lt (hy'.trans (by norm_num))
  · intro w hw
    let y := rellichCartesianPoint w
    have hy : y ∈ ball c (1/8) := hw.1
    have hFyBall : F y ∈ ball z (1/160) := by
      rw [mem_ball, ← hFcenter, r42_far_similarity_dist]
      exact (mul_lt_mul_of_pos_left (mem_ball.mp hy) (by norm_num : 0 < (1/32:ℝ))).trans_le (by norm_num)
    change F y ∈ A ↔ _
    rw [(hGraph _ hFyBall), hFy, r42_far_dropLast_add,r42_far_dropLast_smul,r42_far_dropLast_sub,
      r42_far_height_add,r42_far_height_smul,r42_far_height_sub,
      r42_far_cart_horizontal,r42_far_cart_height,hLocalHeight _ hw.2]
    have hRebase : dropLast q + a • (rellichHorizontalPoint w.1-dropLast c) =
        k+a • rellichHorizontalPoint w.1 := by dsimp [k]; rw [smul_sub]; abel
    rw [hRebase]
    dsimp [h,d]
    rw [← div_eq_inv_mul, div_lt_iff₀ ha]
    constructor <;> intro hx <;> linarith only [hx]

#print axioms r42_far_cap_shape_of_old_marked_chart

end

end ABG4.Periodic
