module

public import ABG4.OctadicWhitney
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
namespace ABG4.OrientedFacetWindows
open Set Harmonic OctadicWhitney RoundedGenerator PhysicalStage
open scoped Matrix RealInnerProductSpace

def vec (x y z : ℝ) : Ambient 3 := WithLp.toLp 2 ![x,y,z]

@[simp] theorem vec_0 (x y z : ℝ) : (vec x y z).ofLp 0 = x := rfl
@[simp] theorem vec_1 (x y z : ℝ) : (vec x y z).ofLp 1 = y := rfl
@[simp] theorem vec_2 (x y z : ℝ) : (vec x y z).ofLp 2 = z := rfl

theorem inner_coords (x y : Ambient 3) :
    ⟪x,y⟫ = x.ofLp 0*y.ofLp 0+x.ofLp 1*y.ofLp 1+x.ofLp 2*y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

section Frame

variable (f : Ambient 2 →ᵃ[ℝ] ℝ)

def normalSquare : ℝ := 1+(slopeX f)^2+(slopeY f)^2
def tangentSquare : ℝ := 1+(slopeY f)^2
noncomputable def normalNorm : ℝ := Real.sqrt (normalSquare f)
noncomputable def tangentNorm : ℝ := Real.sqrt (tangentSquare f)

theorem normalSquare_pos : 0 < normalSquare f := by unfold normalSquare; positivity
theorem tangentSquare_pos : 0 < tangentSquare f := by unfold tangentSquare; positivity
theorem normalNorm_pos : 0 < normalNorm f := Real.sqrt_pos_of_pos (normalSquare_pos f)
theorem tangentNorm_pos : 0 < tangentNorm f := Real.sqrt_pos_of_pos (tangentSquare_pos f)

@[simp] theorem normalNorm_sq : normalNorm f ^ 2 = normalSquare f := Real.sq_sqrt (normalSquare_pos f).le
@[simp] theorem tangentNorm_sq : tangentNorm f ^ 2 = tangentSquare f := Real.sq_sqrt (tangentSquare_pos f).le

def normalVector : Ambient 3 := vec (-slopeX f) (-slopeY f) 1
def firstVector : Ambient 3 := vec (tangentSquare f) (-(slopeX f*slopeY f)) (slopeX f)
def secondVector : Ambient 3 := vec 0 1 (slopeY f)

/-- The upward unit normal is inward for the epigraph. -/
noncomputable def inwardNormal : Ambient 3 := (normalNorm f)⁻¹ • normalVector f

noncomputable def firstTangent : Ambient 3 := (normalNorm f*tangentNorm f)⁻¹ • firstVector f
noncomputable def secondTangent : Ambient 3 := (tangentNorm f)⁻¹ • secondVector f

theorem inwardNormal_upward : 0 < (inwardNormal f).ofLp 2 := by
  change 0 < (normalNorm f)⁻¹*1
  simpa using inv_pos.mpr (normalNorm_pos f)

private theorem normalVector_inner : ⟪normalVector f,normalVector f⟫ = normalSquare f := by
  rw [inner_coords]
  simp only [normalVector,vec_0,vec_1,vec_2,normalSquare]
  ring

private theorem firstVector_inner : ⟪firstVector f,firstVector f⟫ = normalSquare f*tangentSquare f := by
  rw [inner_coords]
  simp only [firstVector,vec_0,vec_1,vec_2,normalSquare,tangentSquare]
  ring

private theorem secondVector_inner : ⟪secondVector f,secondVector f⟫ = tangentSquare f := by
  rw [inner_coords]
  simp only [secondVector,vec_0,vec_1,vec_2,tangentSquare]
  ring

@[simp] theorem normal_inner_self : ⟪inwardNormal f,inwardNormal f⟫ = 1 := by
  rw [inwardNormal,real_inner_smul_left,real_inner_smul_right,normalVector_inner,← normalNorm_sq f]
  field_simp [(normalNorm_pos f).ne']

@[simp] theorem first_inner_self : ⟪firstTangent f,firstTangent f⟫ = 1 := by
  rw [firstTangent,real_inner_smul_left,real_inner_smul_right,firstVector_inner,← normalNorm_sq f,← tangentNorm_sq f]
  field_simp [(normalNorm_pos f).ne',(tangentNorm_pos f).ne']

@[simp] theorem second_inner_self : ⟪secondTangent f,secondTangent f⟫ = 1 := by
  rw [secondTangent,real_inner_smul_left,real_inner_smul_right,secondVector_inner,← tangentNorm_sq f]
  field_simp [(tangentNorm_pos f).ne']

@[simp] theorem first_inner_second : ⟪firstTangent f,secondTangent f⟫ = 0 := by
  rw [firstTangent,secondTangent,real_inner_smul_left,real_inner_smul_right,inner_coords]
  simp only [firstVector,secondVector,vec_0,vec_1,vec_2,tangentSquare]
  ring

@[simp] theorem first_inner_normal : ⟪firstTangent f,inwardNormal f⟫ = 0 := by
  rw [firstTangent,inwardNormal,real_inner_smul_left,real_inner_smul_right,inner_coords]
  simp only [firstVector,normalVector,vec_0,vec_1,vec_2,tangentSquare]
  ring

@[simp] theorem second_inner_normal : ⟪secondTangent f,inwardNormal f⟫ = 0 := by
  rw [secondTangent,inwardNormal,real_inner_smul_left,real_inner_smul_right,inner_coords]
  simp only [secondVector,normalVector,vec_0,vec_1,vec_2]
  ring

@[simp] theorem second_inner_first : ⟪secondTangent f,firstTangent f⟫ = 0 := by
  rw [real_inner_comm, first_inner_second]

@[simp] theorem normal_inner_first : ⟪inwardNormal f,firstTangent f⟫ = 0 := by
  rw [real_inner_comm, first_inner_normal]

@[simp] theorem normal_inner_second : ⟪inwardNormal f,secondTangent f⟫ = 0 := by
  rw [real_inner_comm, second_inner_normal]

private theorem normal_inner_coords (x : Ambient 3) :
    ⟪inwardNormal f,x⟫ = (normalNorm f)⁻¹*(x.ofLp 2-slopeX f*x.ofLp 0-slopeY f*x.ofLp 1) := by
  rw [inwardNormal,real_inner_smul_left,inner_coords]
  simp only [normalVector,vec_0,vec_1,vec_2]
  ring

def firstParentAxis : Ambient 3 := vec 1 0 0

noncomputable def parentAxisProjection : Ambient 3 :=
  firstParentAxis - ⟪inwardNormal f,firstParentAxis⟫ • inwardNormal f

theorem projection_eq_scaled_first :
    parentAxisProjection f = (tangentNorm f/normalNorm f) • firstTangent f := by
  rw [parentAxisProjection,normal_inner_coords]
  apply WithLp.ofLp_injective
  funext j
  fin_cases j <;> simp [firstParentAxis, inwardNormal, firstTangent, normalVector, firstVector, vec]
  all_goals field_simp [(normalNorm_pos f).ne', (tangentNorm_pos f).ne']
  simp only [normalNorm_sq,normalSquare,tangentSquare]
  ring

theorem firstTangent_eq_normalized_projection :
    firstTangent f = ‖parentAxisProjection f‖⁻¹ • parentAxisProjection f := by
  have h1 : ‖firstTangent f‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [← real_inner_self_eq_norm_sq,first_inner_self]
    norm_num
  have hs := div_pos (tangentNorm_pos f) (normalNorm_pos f)
  rw [projection_eq_scaled_first,norm_smul,Real.norm_eq_abs,abs_of_pos hs,h1,mul_one,smul_smul,
    inv_mul_cancel₀ hs.ne',one_smul]

theorem secondTangent_eq_cross :
    secondTangent f = WithLp.toLp 2 ((inwardNormal f).ofLp ⨯₃ (firstTangent f).ofLp) := by
  apply WithLp.ofLp_injective
  funext j
  rw [show (WithLp.toLp 2 ((inwardNormal f).ofLp ⨯₃ (firstTangent f).ofLp) : Ambient 3).ofLp =
    (inwardNormal f).ofLp ⨯₃ (firstTangent f).ofLp from rfl, cross_apply]
  fin_cases j <;> simp [inwardNormal, firstTangent, secondTangent, normalVector, firstVector, secondVector, vec]
  all_goals
    field_simp [(normalNorm_pos f).ne', (tangentNorm_pos f).ne']
    simp only [normalNorm_sq,normalSquare,tangentSquare]
    ring

noncomputable def frameLinear : Ambient 3 →ₗ[ℝ] Ambient 3 :=
  (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0).smulRight (firstTangent f) +
  (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1).smulRight (secondTangent f) +
  (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2).smulRight (inwardNormal f)

theorem frameLinear_apply (x : Ambient 3) : frameLinear f x =
    x.ofLp 0 • firstTangent f + x.ofLp 1 • secondTangent f + x.ofLp 2 • inwardNormal f := rfl

theorem frameLinear_norm (x : Ambient 3) : ‖frameLinear f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, frameLinear_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    first_inner_self, second_inner_self, normal_inner_self, first_inner_second, first_inner_normal,
    second_inner_first, second_inner_normal, normal_inner_first, normal_inner_second,
    Real.norm_eq_abs, sq_abs]
  ring

noncomputable def frameLinearIsometry : Ambient 3 →ₗᵢ[ℝ] Ambient 3 where
  toLinearMap := frameLinear f
  norm_map' := frameLinear_norm f

/-- The ordered frame consists of the projected first parent axis, its
positive cross-product companion, and the inward unit normal. -/
noncomputable def frameEquiv : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3 where
  toLinearEquiv := LinearEquiv.ofInjectiveEndo (frameLinear f) (frameLinearIsometry f).injective
  norm_map' := frameLinear_norm f

theorem frameEquiv_apply (x : Ambient 3) : frameEquiv f x = frameLinear f x := rfl

noncomputable def frameAt (x₀ : Ambient 2) (x : Ambient 3) : Ambient 3 :=
  graphLift f x₀ + frameEquiv f x

theorem frameAt_isometry (x₀ : Ambient 2) : Isometry (frameAt f x₀) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [frameAt, dist_add_left, (frameEquiv f).isometry.dist_eq]

/-- The signed height residual in a parent affine facet is the exact
inward normal coordinate multiplied by the norm of its unnormalized normal. -/
theorem frameLinear_residual (x : Ambient 3) :
    (frameLinear f x).ofLp 2 - slopeX f*(frameLinear f x).ofLp 0 -
      slopeY f*(frameLinear f x).ofLp 1 = normalNorm f*x.ofLp 2 := by
  have h : ⟪inwardNormal f,frameLinear f x⟫ = x.ofLp 2 := by
    rw [frameLinear_apply]
    simp only [inner_add_right,real_inner_smul_right,normal_inner_first,normal_inner_second,normal_inner_self,
      mul_zero,add_zero,zero_add,mul_one]
  rw [normal_inner_coords, ← div_eq_inv_mul] at h
  exact (div_eq_iff (normalNorm_pos f).ne').mp h |>.trans (mul_comm _ _)

theorem firstTangent_first_pos : 0 < (firstTangent f).ofLp 0 := by
  change 0 < (normalNorm f*tangentNorm f)⁻¹ * tangentSquare f
  exact mul_pos (inv_pos.mpr (mul_pos (normalNorm_pos f) (tangentNorm_pos f))) (tangentSquare_pos f)

@[simp] theorem secondTangent_first : (secondTangent f).ofLp 0 = 0 := by
  change (tangentNorm f)⁻¹*0 = 0
  simp

theorem secondTangent_second_pos : 0 < (secondTangent f).ofLp 1 := by
  change 0 < (tangentNorm f)⁻¹*1
  simpa using inv_pos.mpr (tangentNorm_pos f)

noncomputable def projected (x₀ x : Ambient 2) : Ambient 2 :=
  point (x₀.ofLp 0+(firstTangent f).ofLp 0*x.ofLp 0)
    (x₀.ofLp 1+(firstTangent f).ofLp 1*x.ofLp 0+(secondTangent f).ofLp 1*x.ofLp 1)

noncomputable def unprojected (x₀ y : Ambient 2) : Ambient 2 :=
  let u := (y.ofLp 0-x₀.ofLp 0)/(firstTangent f).ofLp 0
  point u ((y.ofLp 1-x₀.ofLp 1-(firstTangent f).ofLp 1*u)/(secondTangent f).ofLp 1)

private theorem point_zero (u v : ℝ) : (point u v).ofLp 0 = u := rfl
private theorem point_one (u v : ℝ) : (point u v).ofLp 1 = v := rfl

private theorem continuous_planar_point {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => point (a x) (b x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by fin_cases i; exact ha; exact hb

/-- Horizontal projection identifies the oriented coordinates in a lifted
facet with the original planar coordinates of the marked cell. -/
noncomputable def planarChart (x₀ : Ambient 2) : Ambient 2 ≃ₜ Ambient 2 where
  toFun := projected f x₀
  invFun := unprojected f x₀
  left_inv := by
    intro x
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change (unprojected f x₀ (projected f x₀ x)).ofLp 0 = x.ofLp 0
      simp only [unprojected,projected,point_zero]
      field_simp [(firstTangent_first_pos f).ne']; ring
    · change (unprojected f x₀ (projected f x₀ x)).ofLp 1 = x.ofLp 1
      simp only [unprojected,projected,point_one,point_zero]
      field_simp [(firstTangent_first_pos f).ne',(secondTangent_second_pos f).ne']; ring
  right_inv := by
    intro x
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change (projected f x₀ (unprojected f x₀ x)).ofLp 0 = x.ofLp 0
      simp only [unprojected,projected,point_zero]
      field_simp [(firstTangent_first_pos f).ne']; ring
    · change (projected f x₀ (unprojected f x₀ x)).ofLp 1 = x.ofLp 1
      simp only [unprojected,projected,point_one,point_zero]
      field_simp [(firstTangent_first_pos f).ne',(secondTangent_second_pos f).ne']; ring
  continuous_toFun := by
    apply continuous_planar_point
    · exact continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    · exact ((continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)))
  continuous_invFun := by
    let he₀ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    let he₁ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    apply continuous_planar_point
    · exact (he₀.sub continuous_const).div_const _
    · exact ((he₁.sub continuous_const).sub (continuous_const.mul ((he₀.sub continuous_const).div_const _))).div_const _

private theorem graphLift_coord (x : Ambient 2) (i : Fin 2) :
    (graphLift f x).ofLp i.castSucc = x.ofLp i := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) i.castSucc = x.ofLp i
  exact Fin.snoc_castSucc _ _ _

private theorem graphLift_height (x : Ambient 2) : (graphLift f x).ofLp 2 = f x := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) (Fin.last 2) = f x
  exact Fin.snoc_last _ _

private theorem planeEmbed_coord (x : Ambient 2) (i : Fin 2) :
    (planeEmbed x).ofLp i.castSucc = x.ofLp i := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 i.castSucc = x.ofLp i
  exact Fin.snoc_castSucc _ _ _

private theorem planeEmbed_height (x : Ambient 2) : (planeEmbed x).ofLp 2 = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

private theorem affine_linear (z : Ambient 2) :
    f.linear z = slopeX f*z.ofLp 0+slopeY f*z.ofLp 1 := by
  have h : z = z.ofLp 0 • point 1 0+z.ofLp 1 • point 0 1 := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [point]
  conv_lhs => rw [h]
  simp only [map_add,map_smul,smul_eq_mul,slopeX,slopeY]
  ring

private theorem affine_difference (x y : Ambient 2) : f x-f y =
    slopeX f*(x.ofLp 0-y.ofLp 0)+slopeY f*(x.ofLp 1-y.ofLp 1) := by
  have aff (z : Ambient 2) : f z = slopeX f*z.ofLp 0+slopeY f*z.ofLp 1+f 0 := by
    simpa only [vadd_eq_add,add_zero,affine_linear] using f.map_vadd (0 : Ambient 2) z
  rw [aff x,aff y]
  ring

theorem frame_aligned (x₀ x : Ambient 2) :
    frameAt f x₀ (planeEmbed x) = graphLift f (planarChart f x₀ x) := by
  have s := frameLinear_residual f (planeEmbed x)
  rw [planeEmbed_height, mul_zero] at s
  let y := frameLinear f (planeEmbed x)
  let z := planarChart f x₀ x
  have h0 : z.ofLp 0 = x₀.ofLp 0+y.ofLp 0 := by
    change (projected f x₀ x).ofLp 0 = x₀.ofLp 0+(frameLinear f (planeEmbed x)).ofLp 0
    rw [projected,point_zero,frameLinear_apply]
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      secondTangent_first,planeEmbed_height,mul_zero,zero_mul,add_zero]
    have hp := planeEmbed_coord x 0
    change (planeEmbed x).ofLp 0 = _ at hp
    rw [hp,mul_comm (x.ofLp 0)]
  have h1 : z.ofLp 1 = x₀.ofLp 1+y.ofLp 1 := by
    change (projected f x₀ x).ofLp 1 = x₀.ofLp 1+(frameLinear f (planeEmbed x)).ofLp 1
    rw [projected,point_one,frameLinear_apply]
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      planeEmbed_height,zero_mul,add_zero]
    have hp := planeEmbed_coord x 0
    have hq := planeEmbed_coord x 1
    change (planeEmbed x).ofLp 0 = _ at hp
    change (planeEmbed x).ofLp 1 = _ at hq
    rw [hp,hq]
    ring
  have h2 : f x₀+y.ofLp 2 = f z := by
    have diff := affine_difference f z x₀
    rw [h0,h1,add_sub_cancel_left,add_sub_cancel_left] at diff
    change y.ofLp 2-slopeX f*y.ofLp 0-slopeY f*y.ofLp 1 = 0 at s
    linarith only [s,diff]
  apply WithLp.ofLp_injective
  funext i
  rw [frameAt,frameEquiv_apply,WithLp.ofLp_add]
  fin_cases i
  · change (graphLift f x₀).ofLp 0+y.ofLp 0 = (graphLift f z).ofLp 0
    have he := graphLift_coord f x₀ 0
    have he' := graphLift_coord f z 0
    change (graphLift f x₀).ofLp 0 = _ at he
    change (graphLift f z).ofLp 0 = _ at he'
    rw [he,he',h0]
  · change (graphLift f x₀).ofLp 1+y.ofLp 1 = (graphLift f z).ofLp 1
    have he := graphLift_coord f x₀ 1
    have he' := graphLift_coord f z 1
    change (graphLift f x₀).ofLp 1 = _ at he
    change (graphLift f z).ofLp 1 = _ at he'
    rw [he,he',h1]
  · change (graphLift f x₀).ofLp 2+y.ofLp 2 = (graphLift f z).ofLp 2
    rwa [graphLift_height, graphLift_height]

end Frame

/-- Vertices of the marked annular triangles in their rotating side frames. -/
noncomputable def ringVertex (i : Fin 4 × Bool) (j : Fin 3) : Ambient 2 :=
  let c := (Certificate.c : ℝ)
  if j=0 then ringPoint i.1 c (-c) else
  if j=2 then ringPoint i.1 (1/2) (1/2) else
  if i.2 then ringPoint i.1 (1/2) (-1/2) else ringPoint i.1 c c

noncomputable def facetVertex : FacetIndex → Fin 3 → Ambient 2
  | .inl i => triangleVertex i
  | .inr i => ringVertex i

private theorem c_pos : 0 < (Certificate.c : ℝ) := by norm_num [Certificate.c, Certificate.a, Certificate.w]
private theorem c_lt_half : (Certificate.c : ℝ) < 1/2 := by norm_num [Certificate.c, Certificate.a, Certificate.w]

theorem facetVertex_mem (i : FacetIndex) (j : Fin 3) : facetVertex i j ∈ markedCell i := by
  rcases i with i | ⟨r,b⟩
  · exact triangleVertex_mem i j
  · cases b <;> fin_cases j <;>
      norm_num [facetVertex,markedCell,profileCell,ringVertex,ringCell,ringDiagonal,Certificate.c,Certificate.a,Certificate.w]

def vertexKey (x : Ambient 2) : ℝ ×ₗ ℝ := toLex (x.ofLp 0,x.ofLp 1)

noncomputable def vertexKeys (i : FacetIndex) : Finset (ℝ ×ₗ ℝ) :=
  Finset.univ.image (vertexKey ∘ facetVertex i)

theorem vertexKeys_nonempty (i : FacetIndex) : (vertexKeys i).Nonempty :=
  ⟨vertexKey (facetVertex i 0),Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

/-- Lexicographic order compares the projected planar coordinates, including
on coplanar ring marks. -/
noncomputable def firstVertex (i : FacetIndex) : Ambient 2 :=
  let key := ofLex ((vertexKeys i).min' (vertexKeys_nonempty i))
  point key.1 key.2

theorem firstVertex_key (i : FacetIndex) :
    vertexKey (firstVertex i) = (vertexKeys i).min' (vertexKeys_nonempty i) := by
  simp only [vertexKey,firstVertex,point_zero,point_one]
  rfl

theorem firstVertex_is_vertex (i : FacetIndex) : ∃ j, firstVertex i = facetVertex i j := by
  have h : vertexKey (firstVertex i) ∈ vertexKeys i := by
    rw [firstVertex_key]
    exact Finset.min'_mem _ _
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  have eq := toLex.injective hj.symm
  have h0 := congrArg Prod.fst eq
  have h1 := congrArg Prod.snd eq
  refine ⟨j,?_⟩
  apply WithLp.ofLp_injective
  funext k
  fin_cases k
  · exact h0
  · exact h1

theorem firstVertex_lex_le (i : FacetIndex) (j : Fin 3) :
    vertexKey (firstVertex i) ≤ vertexKey (facetVertex i j) := by
  rw [firstVertex_key]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem firstVertex_mem (i : FacetIndex) : firstVertex i ∈ markedCell i := by
  obtain ⟨j,hj⟩ := firstVertex_is_vertex i
  rw [hj]
  exact facetVertex_mem i j

private def scalar (a b c : ℝ) (x : Ambient 2) : ℝ := a*x.ofLp 0+b*x.ofLp 1+c

private theorem scalar_isOpenMap (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : IsOpenMap (scalar a b c) := by
  let L : Ambient 2 →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0).smulRight a + (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1).smulRight b
  have he (x : Ambient 2) : L x = a*x.ofLp 0+b*x.ofLp 1 := by
    change x.ofLp 0*a+x.ofLp 1*b = _
    ring
  have hs : Function.Surjective L := by
    intro y
    rcases h with ha | hb
    · refine ⟨point (y/a) 0,?_⟩
      rw [he,point_zero,point_one]
      field_simp [ha]; ring
    · refine ⟨point 0 (y/b),?_⟩
      rw [he,point_zero,point_one]
      field_simp [hb]; ring
  have hcomp : scalar a b c = (Homeomorph.addRight c) ∘ L := by
    funext x
    change a*x.ofLp 0+b*x.ofLp 1+c = L x+c
    rw [he]
  rw [hcomp]
  exact (Homeomorph.addRight c).isOpenMap.comp (L.isOpenMap_of_finiteDimensional hs)

private theorem image_interior_strict_upper {S : Set (Ambient 2)} {g : Ambient 2 → ℝ}
    (hop : IsOpenMap g) {x : Ambient 2} (hx : x ∈ interior S) {a : ℝ} (hs : ∀ y ∈ S, g y ≤ a) : g x < a := by
  have hi : g x ∈ interior (Iic a) := interior_maximal
    (by rintro _ ⟨y,hy,rfl⟩; exact hs y (interior_subset hy))
    (hop _ isOpen_interior) ⟨x,hx,rfl⟩
  simpa only [interior_Iic,mem_Iio] using hi

private theorem image_interior_strict_lower {S : Set (Ambient 2)} {g : Ambient 2 → ℝ}
    (hop : IsOpenMap g) {x : Ambient 2} (hx : x ∈ interior S) {a : ℝ} (hs : ∀ y ∈ S, a ≤ g y) : a < g x := by
  have hi : g x ∈ interior (Ici a) := interior_maximal
    (by rintro _ ⟨y,hy,rfl⟩; exact hs y (interior_subset hy))
    (hop _ isOpen_interior) ⟨x,hx,rfl⟩
  simpa only [interior_Ici,mem_Ioi] using hi

private theorem tau_pos : 0 < (Certificate.tau : ℝ) := by
  norm_num [Certificate.tau,Certificate.eps,Certificate.delta]

private theorem cellCoord_open (k : Fin 2) (i : Fin meshSize) : IsOpenMap (cellCoordinate k i) := by
  let τ := (Certificate.tau : ℝ)
  let c := (Certificate.c : ℝ)
  have ht : τ⁻¹ ≠ 0 := inv_ne_zero tau_pos.ne'
  fin_cases k
  · change IsOpenMap (cellCoordinate 0 i)
    have eq : (cellCoordinate 0 i : Ambient 2 → ℝ) = scalar τ⁻¹ 0 (c/τ-i.val) := by
      funext x
      rw [cellCoordinate_apply,meshCoordinate_apply]
      change (x.ofLp 0+c)/τ-i.val = τ⁻¹*x.ofLp 0+0*x.ofLp 1+(c/τ-i.val)
      simp only [div_eq_mul_inv]
      ring
    rw [eq]
    exact scalar_isOpenMap _ _ _ (Or.inl ht)
  · change IsOpenMap (cellCoordinate 1 i)
    have eq : (cellCoordinate 1 i : Ambient 2 → ℝ) = scalar 0 τ⁻¹ (c/τ-i.val) := by
      funext x
      rw [cellCoordinate_apply,meshCoordinate_apply]
      change (x.ofLp 1+c)/τ-i.val = 0*x.ofLp 0+τ⁻¹*x.ofLp 1+(c/τ-i.val)
      simp only [div_eq_mul_inv]
      ring
    rw [eq]
    exact scalar_isOpenMap _ _ _ (Or.inr ht)

private theorem meshDiag_open (i j : Fin meshSize) :
    IsOpenMap (fun x => cellCoordinate 0 i x-cellCoordinate 1 j x) := by
  let τ := (Certificate.tau : ℝ)
  let c := (Certificate.c : ℝ)
  have eq : (fun x => cellCoordinate 0 i x-cellCoordinate 1 j x) = scalar τ⁻¹ (-τ⁻¹) ((j.val:ℝ)-i.val) := by
    funext x
    rw [cellCoordinate_apply,cellCoordinate_apply,meshCoordinate_apply,meshCoordinate_apply]
    change (x.ofLp 0+c)/τ-i.val-((x.ofLp 1+c)/τ-j.val) =
      τ⁻¹*x.ofLp 0+(-τ⁻¹)*x.ofLp 1+((j.val:ℝ)-(i.val:ℝ))
    simp only [div_eq_mul_inv]
    ring
  rw [eq]
  exact scalar_isOpenMap _ _ _ (Or.inl (inv_ne_zero tau_pos.ne'))

theorem triangleInterior_strict {i j : Fin meshSize} {b : Bool} {x : Ambient 2}
    (hx : x ∈ interior (triangleCell (i,j,b))) :
    cellCoordinate 0 i x ∈ Ioo (0:ℝ) 1 ∧ cellCoordinate 1 j x ∈ Ioo (0:ℝ) 1 ∧
    if b then cellCoordinate 1 j x < cellCoordinate 0 i x else cellCoordinate 0 i x < cellCoordinate 1 j x := by
  have u : cellCoordinate 0 i x ∈ Ioo (0:ℝ) 1 :=
    ⟨image_interior_strict_lower (cellCoord_open 0 i) hx fun _ hy => hy.1.1,
      image_interior_strict_upper (cellCoord_open 0 i) hx fun _ hy => hy.1.2⟩
  have v : cellCoordinate 1 j x ∈ Ioo (0:ℝ) 1 :=
    ⟨image_interior_strict_lower (cellCoord_open 1 j) hx fun _ hy => hy.2.1.1,
      image_interior_strict_upper (cellCoord_open 1 j) hx fun _ hy => hy.2.1.2⟩
  refine ⟨u,v,?_⟩
  cases b
  · have hs : cellCoordinate 0 i x-cellCoordinate 1 j x < 0 :=
      image_interior_strict_upper (meshDiag_open i j) hx fun _ hy => sub_nonpos.mpr hy.2.2
    exact sub_neg.mp hs
  · have hs : 0 < cellCoordinate 0 i x-cellCoordinate 1 j x :=
      image_interior_strict_lower (meshDiag_open i j) hx fun _ hy => sub_nonneg.mpr hy.2.2
    exact sub_pos.mp hs

private theorem index_eq_of_Ioo {i j : Fin meshSize} {t : ℝ}
    (hi : t-(i.val:ℝ) ∈ Ioo 0 1) (hj : t-(j.val:ℝ) ∈ Ioo 0 1) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hi.2,hj.1,h']
  · exact h
  · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hj.2,hi.1,h']

private theorem triangleMarks_eq {i j : TriangleIndex} {x : Ambient 2}
    (hx : x ∈ interior (triangleCell i)) (hy : x ∈ interior (triangleCell j)) : i = j := by
  obtain ⟨i₀,i₁,a⟩ := i
  obtain ⟨j₀,j₁,b⟩ := j
  obtain ⟨hu,hv,hd⟩ := triangleInterior_strict hx
  obtain ⟨ku,kv,kd⟩ := triangleInterior_strict hy
  simp only [cellCoordinate_apply] at hu hv ku kv
  have e₀ := index_eq_of_Ioo hu ku
  have e₁ := index_eq_of_Ioo hv kv
  subst j₀
  subst j₁
  cases a <;> cases b
  · rfl
  · exact (not_lt_of_gt hd kd).elim
  · exact (not_lt_of_gt hd kd).elim
  · rfl

private theorem meshSize_mul_tau : (meshSize:ℝ)*(Certificate.tau:ℝ) = 2*(Certificate.c:ℝ) := by
  have e := congrArg (fun t : ℚ => (t:ℝ)) PhysicalStage.r42_meshAxis_endpoints.2.2
  change (PhysicalStage.r42MeshAxis meshSize:ℝ) = (Certificate.c:ℝ) at e
  simp only [PhysicalStage.r42MeshAxis,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast] at e
  linarith only [e]

private theorem mesh_coordinate_bound (k : Fin 2) (i : Fin meshSize) {x : Ambient 2}
    (h : cellCoordinate k i x ∈ Ioo (0:ℝ) 1) : |x.ofLp k| < (Certificate.c:ℝ) := by
  rw [mem_Ioo,cellCoordinate_apply,meshCoordinate_apply,sub_pos,sub_lt_iff_lt_add,
    lt_div_iff₀ tau_pos,div_lt_iff₀ tau_pos] at h
  have hlo : (0:ℝ) ≤ (i.val:ℝ)*(Certificate.tau:ℝ) := mul_nonneg (Nat.cast_nonneg _) tau_pos.le
  have hix : (i.val:ℝ)+1 ≤ meshSize := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hhi := mul_le_mul_of_nonneg_right hix tau_pos.le
  rw [meshSize_mul_tau] at hhi
  exact abs_lt.mpr ⟨by linarith only [h.1,hlo], by linarith only [h.2,hhi]⟩

theorem triangleInterior_inside_collar {i : TriangleIndex} {x : Ambient 2}
    (hx : x ∈ interior (triangleCell i)) (k : Fin 2) : |x.ofLp k| < (Certificate.c:ℝ) := by
  obtain ⟨i,j,b⟩ := i
  have s := triangleInterior_strict hx
  fin_cases k
  · exact mesh_coordinate_bound 0 i s.1
  · exact mesh_coordinate_bound 1 j s.2.1

private theorem ringAffine_open (r : Fin 4) {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsOpenMap (fun x => a*ringP r x+b*ringQ r x+c) := by
  fin_cases r
  · exact scalar_isOpenMap _ _ _ h
  · have hn : -b ≠ 0 ∨ a ≠ 0 := h.symm.imp neg_ne_zero.mpr id
    convert scalar_isOpenMap (-b) a c hn using 1
    funext x
    simp [ringP,ringQ,xCoord,yCoord,scalar]
    ring
  · have hn : -a ≠ 0 ∨ -b ≠ 0 := h.imp neg_ne_zero.mpr neg_ne_zero.mpr
    convert scalar_isOpenMap (-a) (-b) c hn using 1
    funext x
    simp [ringP,ringQ,xCoord,yCoord,scalar]
  · have hn : b ≠ 0 ∨ -a ≠ 0 := h.symm.imp id neg_ne_zero.mpr
    convert scalar_isOpenMap b (-a) c hn using 1
    funext x
    simp [ringP,ringQ,xCoord,yCoord,scalar]
    ring

private theorem ringP_open (r : Fin 4) : IsOpenMap (ringP r) := by
  simpa only [one_mul,zero_mul,add_zero] using
    (ringAffine_open r (a := 1) (b := 0) (c := 0) (Or.inl (by norm_num)))

private theorem ringDiag_open (r : Fin 4) : IsOpenMap (ringDiagonal r) := by
  let c := (Certificate.c : ℝ)
  let d := (1/2+c)/(1/2-c)
  have e : ringDiagonal r = fun x => (-d)*ringP r x+1*ringQ r x+(d*c+c) := by
    funext x
    change ringQ r x-d*(ringP r x-c)+c = _
    ring
  rw [e]
  exact ringAffine_open _ (Or.inr (by norm_num))

theorem ringInterior_strict {r : Fin 4} {b : Bool} {x : Ambient 2}
    (hx : x ∈ interior (ringCell (r,b))) :
    (Certificate.c:ℝ) < ringP r x ∧ ringP r x < 1/2 ∧ -ringP r x < ringQ r x ∧ ringQ r x < ringP r x ∧
      if b then ringDiagonal r x < 0 else 0 < ringDiagonal r x := by
  have hlo : IsOpenMap (fun x => ringP r x+ringQ r x) := by
    simpa only [one_mul,add_zero] using
      ringAffine_open r (a:=1) (b:=1) (c:=0) (Or.inl (by norm_num))
  have hup : IsOpenMap (fun x => ringQ r x-ringP r x) := by
    have hh := ringAffine_open r (a:=(-1)) (b:=1) (c:=0) (Or.inl (by norm_num))
    simpa only [neg_one_mul,one_mul,add_zero,zero_add,sub_eq_add_neg,add_comm] using hh
  have lo := image_interior_strict_lower hlo hx (a:=0) fun y hy => by
    have hy' := hy.2.2.1
    linarith only [hy']
  have up := image_interior_strict_upper hup hx (a:=0) fun _ hy => sub_nonpos.mpr hy.2.2.2.1
  refine ⟨image_interior_strict_lower (ringP_open r) hx fun _ hy => hy.1,
    image_interior_strict_upper (ringP_open r) hx fun _ hy => hy.2.1, ?_, sub_neg.mp up, ?_⟩
  · linarith only [lo]
  · cases b
    · exact image_interior_strict_lower (ringDiag_open r) hx fun _ hy => hy.2.2.2.2
    · exact image_interior_strict_upper (ringDiag_open r) hx fun _ hy => hy.2.2.2.2

private theorem ringMarks_eq {i j : Fin 4 × Bool} {x : Ambient 2}
    (hx : x ∈ interior (ringCell i)) (hy : x ∈ interior (ringCell j)) : i = j := by
  obtain ⟨r,a⟩ := i
  obtain ⟨s,b⟩ := j
  obtain ⟨hp,_,hq₀,hq₁,hd⟩ := ringInterior_strict hx
  obtain ⟨kp,_,kq₀,kq₁,kd⟩ := ringInterior_strict hy
  have e : r=s := by
    fin_cases r <;> fin_cases s <;>
      simp [ringP,ringQ,xCoord,yCoord] at hp kp hq₀ hq₁ kq₀ kq₁ ⊢
    all_goals linarith only [hp,kp,hq₀,hq₁,kq₀,kq₁,c_pos]
  subst s
  cases a <;> cases b
  · rfl
  · exact (not_lt_of_gt hd kd).elim
  · exact (not_lt_of_gt hd kd).elim
  · rfl

private theorem no_triangle_ring_overlap {i : TriangleIndex} {j : Fin 4 × Bool} {x : Ambient 2}
    (hx : x ∈ interior (triangleCell i)) (hy : x ∈ interior (ringCell j)) : False := by
  have h0 := abs_lt.mp (triangleInterior_inside_collar hx 0)
  have h1 := abs_lt.mp (triangleInterior_inside_collar hx 1)
  obtain ⟨r,b⟩ := j
  have hp := (ringInterior_strict hy).1
  fin_cases r <;> simp [ringP,xCoord,yCoord] at hp <;> linarith only [h0.1,h0.2,h1.1,h1.2,hp]

/-- Different central triangles and flat ring marks can meet only outside
their relative interiors. -/
theorem marked_interiors_disjoint {i j : FacetIndex} (hne : i ≠ j) :
    Disjoint (interior (markedCell i)) (interior (markedCell j)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases i with i | i <;> rcases j with j | j
  · exact hne (congrArg Sum.inl (triangleMarks_eq hx hy))
  · exact no_triangle_ring_overlap hx hy
  · exact no_triangle_ring_overlap hy hx
  · exact hne (congrArg Sum.inr (ringMarks_eq hx hy))

private theorem dropLast_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤ _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem planeEmbed_isometry : Isometry (@planeEmbed 2) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_three,Fin.sum_univ_two]
  have h0 := planeEmbed_coord x 0
  have h1 := planeEmbed_coord x 1
  have k0 := planeEmbed_coord y 0
  have k1 := planeEmbed_coord y 1
  change (planeEmbed x).ofLp 0 = _ at h0
  change (planeEmbed x).ofLp 1 = _ at h1
  change (planeEmbed y).ofLp 0 = _ at k0
  change (planeEmbed y).ofLp 1 = _ at k1
  rw [h0,h1,k0,k1,planeEmbed_height,planeEmbed_height,dist_self]
  simp

private theorem dist_planeEmbed_dropLast (z : Ambient 3) : dist (planeEmbed (dropLast z)) z = |z.ofLp 2| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  have h0 := planeEmbed_coord (dropLast z) 0
  have h1 := planeEmbed_coord (dropLast z) 1
  change (planeEmbed (dropLast z)).ofLp 0 = z.ofLp 0 at h0
  change (planeEmbed (dropLast z)).ofLp 1 = z.ofLp 1 at h1
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_three,h0,h1,planeEmbed_height,dist_self,dist_self]
  simp

/-- The normalized interior uses the prescribed parent-axis tangent and
the lexicographically first projected vertex. -/
noncomputable def normalizedInterior (h : NodeIndex → ℝ) (i : FacetIndex) : Set (Ambient 2) :=
  (planarChart (markedHeight h i) (firstVertex i)) ⁻¹' interior (markedCell i)

def catalog (h : NodeIndex → ℝ) (i : FacetIndex) : Set Square := {q | Maximal 0 (normalizedInterior h i) q}

noncomputable def window (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) : Set (Ambient 3) :=
  frameAt (markedHeight h i) (firstVertex i) '' ((intrinsicPlacement 0 q).chart '' SixFaces.horizontalPyramid)

theorem normalizedInterior_open (h : NodeIndex → ℝ) (i : FacetIndex) : IsOpen (normalizedInterior h i) :=
  isOpen_interior.preimage ((planarChart (markedHeight h i) (firstVertex i)).continuous)

theorem normalizedInterior_bounded (h : NodeIndex → ℝ) (i : FacetIndex) :
    Bornology.IsBounded (normalizedInterior h i) := by
  let e := planarChart (markedHeight h i) (firstVertex i)
  apply ((markedCell_compact i).image e.symm.continuous).isBounded.subset
  intro x hx
  exact ⟨e x,interior_subset hx,e.symm_apply_apply x⟩

theorem catalog_nonempty (h : NodeIndex → ℝ) (i : FacetIndex) : (catalog h i).Nonempty := by
  let e := planarChart (markedHeight h i) (firstVertex i)
  obtain ⟨x,hx⟩ := markedCell_interior_nonempty i
  have hx' : e.symm x ∈ normalizedInterior h i := by
    change e (e.symm x) ∈ interior (markedCell i)
    rwa [e.apply_symm_apply]
  obtain ⟨q,hq,_⟩ := maximal_closed_cover 0 (normalizedInterior_open h i) hx'
  exact ⟨q,hq⟩

theorem catalog_finite_level (h : NodeIndex → ℝ) (i : FacetIndex) (k : ℕ) :
    {q : Square | q.level = k ∧ q ∈ catalog h i}.Finite :=
  finite_maximal_level 0 (normalizedInterior_bounded h i) k

theorem catalog_cover (h : NodeIndex → ℝ) (i : FacetIndex) {x : Ambient 2}
    (hx : x ∈ normalizedInterior h i) (hgrid : x ∉ gridLines 0) :
    ∃ q ∈ catalog h i, x ∈ openSquare 0 q :=
  maximal_open_cover 0 (normalizedInterior_open h i) hx hgrid

private theorem projected_margin :
    Real.sqrt (1+(Certificate.slope:ℝ)^2)*(8+(Certificate.b:ℝ)) < 10*Real.sqrt 3 := by
  have hb : (0:ℝ) ≤ 8+(Certificate.b:ℝ) := by norm_num [Certificate.b]
  have hl : (0:ℝ) ≤ 1+(Certificate.slope:ℝ)^2 := by positivity
  have geo : (8+(Certificate.b:ℝ))^2*(1+(Certificate.slope:ℝ)^2) < 300 := by
    exact_mod_cast Certificate.mixed_geometry.2.2.1
  apply (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hb) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hl,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith only [geo]

/-- The actual oriented normal child pyramid projects strictly into its
own marked facet. The slope bound is the one used in the R42 margin. -/
theorem window_projects_inside (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i)
    (hL : ∀ x y, |markedHeight h i x-markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y)
    {y : Ambient 3} (hy : y ∈ window h i q) : dropLast y ∈ interior (markedCell i) := by
  obtain ⟨v,hv,rfl⟩ := hy
  let f := markedHeight h i
  let a := firstVertex i
  let e := planarChart f a
  let F := frameAt f a
  let x := dropLast v
  let b := e.symm (dropLast (F v))
  have hq' : Maximal 0 (normalizedInterior h i) q := hq
  have hx : x ∈ closedSquare 0 q := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hv)
  change dropLast (F v) ∈ interior (markedCell i)
  by_contra hnot
  have hn : b ∉ normalizedInterior h i := by
    change e b ∉ interior (markedCell i)
    simpa only [b,e.apply_symm_apply] using hnot
  have hclear := hq'.1.2 x hx b hn
  have hdist : dist x b = dist (graphLift f (e x)) (graphLift f (dropLast (F v))) := by
    have hd : dist (F (planeEmbed x)) (F (planeEmbed b)) = dist x b := by
      rw [(frameAt_isometry f a).dist_eq,planeEmbed_isometry.dist_eq]
    change dist (frameAt f a (planeEmbed x)) (frameAt f a (planeEmbed b)) = _ at hd
    rw [frame_aligned,frame_aligned] at hd
    change dist (graphLift f (e x)) (graphLift f (e b)) = dist x b at hd
    simpa only [b,e.apply_symm_apply] using hd.symm
  have hproj : dist (e x) (dropLast (F v)) ≤ |v.ofLp 2| := by
    have hp := dropLast_dist_le (F (planeEmbed x)) (F v)
    change dist (dropLast (frameAt f a (planeEmbed x))) (dropLast (F v)) ≤
      dist (frameAt f a (planeEmbed x)) (F v) at hp
    rw [(frameAt_isometry f a).dist_eq, frame_aligned,dropLast_graphLift] at hp
    rwa [dist_planeEmbed_dropLast] at hp
  have hv' := intrinsicWindow_height hv
  have hc : (1/10:ℝ) ≤ 8+(Certificate.b:ℝ) := by norm_num [Certificate.b]
  have hwidth : octadicScale q.level/10 ≤ (8+(Certificate.b:ℝ))*octadicScale q.level := by
    rw [div_eq_mul_inv,mul_comm (octadicScale q.level), ← one_div]
    exact mul_le_mul_of_nonneg_right hc (octadicScale_pos _).le
  have hl := graphLift_dist_le f hL (e x) (dropLast (F v))
  have hg := mul_le_mul_of_nonneg_left (hproj.trans (hv'.trans hwidth)) (Real.sqrt_nonneg (1+(Certificate.slope:ℝ)^2))
  have hh := mul_lt_mul_of_pos_right projected_margin (octadicScale_pos q.level)
  rw [mul_assoc] at hh
  rw [hdist] at hclear
  exact (not_lt_of_ge (hclear.trans (hl.trans hg))) hh

/-- Children on distinct marked facets have disjoint full pyramid windows. -/
theorem different_facet_windows_disjoint (h : NodeIndex → ℝ) {i j : FacetIndex} {q r : Square}
    (hne : i ≠ j) (hq : q ∈ catalog h i) (hr : r ∈ catalog h j)
    (hi : ∀ x y, |markedHeight h i x-markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y)
    (hj : ∀ x y, |markedHeight h j x-markedHeight h j y| ≤ (Certificate.slope:ℝ)*dist x y) :
    Disjoint (window h i q) (window h j r) := by
  exact Set.disjoint_left.mpr fun _ hx hy => (Set.disjoint_left.mp (marked_interiors_disjoint hne))
    (window_projects_inside h i hq hi hx) (window_projects_inside h j hr hj hy)

theorem same_facet_windows_disjoint (h : NodeIndex → ℝ) (i : FacetIndex) {q r : Square}
    (hq : q ∈ catalog h i) (hr : r ∈ catalog h i) (hne : q ≠ r) :
    Disjoint (window h i q) (window h i r) :=
  sameFacet_windows_disjoint hq hr hne _ (frameAt_isometry _ _).injective

private theorem cell_projected_distance (i : TriangleIndex) {x y : Ambient 2}
    (hx : x ∈ triangleCell i) (hy : y ∈ triangleCell i) :
    dist x y ≤ Real.sqrt 2*(Certificate.tau:ℝ) := by
  obtain ⟨a,b,σ⟩ := i
  have h (k : Fin 2) (j : Fin meshSize) (hx' : cellCoordinate k j x ∈ Icc (0:ℝ) 1)
      (hy' : cellCoordinate k j y ∈ Icc (0:ℝ) 1) : |x.ofLp k-y.ofLp k| ≤ (Certificate.tau:ℝ) := by
    have hdiff : x.ofLp k-y.ofLp k = (Certificate.tau:ℝ)*(cellCoordinate k j x-cellCoordinate k j y) := by
      rw [cellCoordinate_apply,cellCoordinate_apply,meshCoordinate_apply,meshCoordinate_apply]
      field_simp [tau_pos.ne']
      ring
    rw [hdiff,abs_mul,abs_of_pos tau_pos]
    have S : |cellCoordinate k j x-cellCoordinate k j y| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hx'.1,hy'.2],by linarith only [hx'.2,hy'.1]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left S tau_pos.le
  have h0 := h 0 a hx.1 hy.1
  have h1 := h 1 b hx.2.1 hy.2.1
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) tau_pos.le)).mp
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [Real.dist_eq]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith only [h2,h3]

private theorem square_contains_width (q : Square) :
    ∃ x ∈ closedSquare 0 q, ∃ y ∈ closedSquare 0 q, dist x y = octadicScale q.level := by
  let x := lowerCorner 0 q
  let y := point (upper 0 q 0) (lower 0 q 1)
  have h0 : lower 0 q 0 ≤ upper 0 q 0 := by
    rw [upper_eq_lower_add_width]
    exact le_add_of_nonneg_right (octadicScale_pos _).le
  have h1 : lower 0 q 1 ≤ upper 0 q 1 := by
    rw [upper_eq_lower_add_width]
    exact le_add_of_nonneg_right (octadicScale_pos _).le
  have hy : y ∈ closedSquare 0 q := by
    intro i
    fin_cases i
    · exact ⟨h0,le_rfl⟩
    · exact ⟨le_rfl,h1⟩
  refine ⟨x,lowerCorner_mem _ _,y,hy,?_⟩
  apply (sq_eq_sq₀ dist_nonneg (octadicScale_pos _).le).mp
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two]
  change dist (lower 0 q 0) (upper 0 q 0)^2+dist (lower 0 q 1) (lower 0 q 1)^2 = _
  rw [dist_self,upper_eq_lower_add_width,Real.dist_eq,show lower 0 q 0-(lower 0 q 0+octadicScale q.level) =
    -octadicScale q.level from by ring,abs_neg,abs_of_pos (octadicScale_pos _)]
  simp

private theorem catalog_distance_isometry (h : NodeIndex → ℝ) (i : FacetIndex) (a b : Ambient 2) :
    dist (graphLift (markedHeight h i) (planarChart (markedHeight h i) (firstVertex i) a))
      (graphLift (markedHeight h i) (planarChart (markedHeight h i) (firstVertex i) b)) = dist a b := by
  rw [← frame_aligned,← frame_aligned,(frameAt_isometry _ _).dist_eq,planeEmbed_isometry.dist_eq]

theorem central_catalog_width_le (h : NodeIndex → ℝ) (i : TriangleIndex) {q : Square}
    (hq : q ∈ catalog h (.inl i))
    (hL : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤ (Certificate.slope:ℝ)*dist x y) :
    octadicScale q.level ≤ 3*(Certificate.tau:ℝ) := by
  let f := markedHeight h (.inl i)
  let e := planarChart f (firstVertex (.inl i))
  obtain ⟨x,hx,y,hy,hd⟩ := square_contains_width q
  have hg : Maximal 0 (normalizedInterior h (.inl i)) q := hq
  have hx' : e x ∈ triangleCell i := interior_subset (hg.1.subset hx)
  have hy' : e y ∈ triangleCell i := interior_subset (hg.1.subset hy)
  have hp := cell_projected_distance i hx' hy'
  have hl := graphLift_dist_le f hL (e x) (e y)
  have hl' : dist (graphLift f (e x)) (graphLift f (e y)) = octadicScale q.level := by
    exact (catalog_distance_isometry h (.inl i) x y).trans hd
  rw [hl'] at hl
  have hc : Real.sqrt (1+(Certificate.slope:ℝ)^2)*Real.sqrt 2 ≤ 3 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Certificate.slope]
  exact hl.trans ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc tau_pos.le))

private theorem coord_dist_le (x y : Ambient 3) (j : Fin 3) : |x.ofLp j-y.ofLp j| ≤ dist x y := by
  simpa only [dist_eq_norm,WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x-y) j)

/-- Central children fit in the half pyramid, with slope `b`, using the
published (H₀+3bτ) collar inequality and the certified parent depth. -/
theorem central_window_half_pyramid (h : NodeIndex → ℝ) (i : TriangleIndex) {q : Square}
    (hq : q ∈ catalog h (.inl i))
    (hL : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤ (Certificate.slope:ℝ)*dist x y)
    (depth : ∀ x ∈ triangleCell i, |markedHeight h (.inl i) x| ≤ 2*(Certificate.eps:ℝ))
    {z : Ambient 3} (hz : z ∈ window h (.inl i) q) (j : Fin 2) :
    |z.ofLp 2| < (Certificate.b:ℝ)*(1/2-|z.ofLp j.castSucc|) := by
  have hz' := triangleInterior_inside_collar (window_projects_inside h (.inl i) hq hL hz) j
  obtain ⟨v,hv,rfl⟩ := hz
  let f := markedHeight h (.inl i)
  let a := firstVertex (.inl i)
  let F := frameAt f a
  let x := dropLast v
  have hx : x ∈ closedSquare 0 q := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hv)
  have hg : Maximal 0 (normalizedInterior h (.inl i)) q := hq
  have hbase : planarChart f a x ∈ triangleCell i := interior_subset (hg.1.subset hx)
  have hdep := depth (planarChart f a x) hbase
  have hd := coord_dist_le (F v) (F (planeEmbed x)) 2
  change |(F v).ofLp 2-(frameAt f a (planeEmbed x)).ofLp 2| ≤ dist (F v) (F (planeEmbed x)) at hd
  rw [frame_aligned,graphLift_height,(frameAt_isometry f a).dist_eq,dist_comm v,dist_planeEmbed_dropLast] at hd
  have hheight := (abs_add_le ((F v).ofLp 2-f (planarChart f a x)) (f (planarChart f a x))).trans
    (add_le_add (hd.trans (intrinsicWindow_height hv)) hdep)
  rw [sub_add_cancel] at hheight
  have hw := central_catalog_width_le h i hq hL
  have hb : (Certificate.b:ℝ) = 1/10 := by norm_num [Certificate.b]
  have hbound : |(F v).ofLp 2| ≤ 2*(Certificate.eps:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ) := by
    rw [hb]
    linarith only [hheight,hw]
  have hgeom : 2*(Certificate.eps:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ) <
      (Certificate.b:ℝ)*(1/2-(Certificate.c:ℝ)-3*(Certificate.b:ℝ)*(Certificate.tau:ℝ)) := by
    have hGeomRat := (Rat.cast_lt (K := ℝ)).mpr Certificate.mixed_geometry.2.1
    push_cast at hGeomRat
    exact hGeomRat
  apply hbound.trans_lt (hgeom.trans_le ?_)
  change |(dropLast (F v)).ofLp j| < (Certificate.c:ℝ) at hz'
  change (Certificate.b:ℝ)*(1/2-(Certificate.c:ℝ)-3*(Certificate.b:ℝ)*(Certificate.tau:ℝ)) ≤
    (Certificate.b:ℝ)*(1/2-|(dropLast (F v)).ofLp j|)
  have hr : 0 ≤ 3*(Certificate.b:ℝ)*(Certificate.tau:ℝ) := by rw [hb]; exact mul_nonneg (by norm_num) tau_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith only [hz',hr]) (by rw [hb]; norm_num)

private theorem flat_frameLinear (v : Ambient 3) : frameLinear (0 : Ambient 2 →ᵃ[ℝ] ℝ) v = v := by
  have sx : slopeX (0 : Ambient 2 →ᵃ[ℝ] ℝ) = 0 :=
    LinearMap.zero_apply (point 1 0)
  have sy : slopeY (0 : Ambient 2 →ᵃ[ℝ] ℝ) = 0 :=
    LinearMap.zero_apply (point 0 1)
  apply WithLp.ofLp_injective
  funext j
  rw [frameLinear_apply]
  fin_cases j <;>
    norm_num [inwardNormal,firstTangent,secondTangent,normalVector,firstVector,secondVector,
      normalNorm,tangentNorm,normalSquare,tangentSquare,sx,sy,vec] <;> rfl

private theorem flat_graphLift (x : Ambient 2) :
    graphLift (0 : Ambient 2 →ᵃ[ℝ] ℝ) x = planeEmbed x := rfl

private theorem flat_frameAt (a : Ambient 2) (v : Ambient 3) :
    frameAt (0 : Ambient 2 →ᵃ[ℝ] ℝ) a v = planeEmbed a + v := by
  rw [frameAt,frameEquiv_apply,flat_frameLinear,flat_graphLift]

private theorem ringInterior_inside_outer_square {i : Fin 4 × Bool} {x : Ambient 2}
    (hx : x ∈ interior (ringCell i)) (j : Fin 2) : |x.ofLp j| < 1/2 := by
  obtain ⟨r,b⟩ := i
  obtain ⟨_,hp,hl,hu,_⟩ := ringInterior_strict hx
  apply abs_lt.mpr
  fin_cases r <;> fin_cases j <;> simp [ringP,ringQ,xCoord,yCoord] at hp hl hu ⊢ <;>
    constructor <;> linarith only [hp,hl,hu]

private theorem exists_nearest_side {x : Ambient 2} (j : Fin 2) (hx : |x.ofLp j| < 1/2) :
    ∃ y : Ambient 2, |y.ofLp j| = 1/2 ∧ dist x y = 1/2-|x.ofLp j| := by
  let t : ℝ := if 0 ≤ x.ofLp j then 1/2 else -1/2
  let y : Ambient 2 := WithLp.toLp 2 (fun k => if k = j then t else x.ofLp k)
  have hj : y.ofLp j = t := ite_eq_left rfl
  have hk : ∀ k ≠ j, y.ofLp k = x.ofLp k := fun _ hne => ite_eq_right hne
  refine ⟨y,?_,?_⟩
  · rw [hj]
    dsimp only [t]
    split <;> norm_num
  · have help : dist x y = |x.ofLp j-t| := by
      apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
      rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two]
      fin_cases j
      · change y.ofLp 0 = t at hj
        rw [hj,hk 1 (by decide),dist_self,Real.dist_eq]
        simp
      · change y.ofLp 1 = t at hj
        rw [hj,hk 0 (by decide),dist_self,Real.dist_eq]
        simp
    rw [help]
    dsimp only [t]
    split_ifs with hn
    · rw [abs_of_nonneg hn,abs_of_neg]
      · ring
      · linarith only [(abs_lt.mp hx).2]
    · rw [abs_of_neg (lt_of_not_ge hn),abs_of_pos]
      · ring
      · linarith only [(abs_lt.mp hx).1]

theorem ring_slope (h : NodeIndex → ℝ) (i : Fin 4 × Bool) (x y : Ambient 2) :
    |markedHeight h (.inr i) x - markedHeight h (.inr i) y| ≤ (Certificate.slope:ℝ)*dist x y := by
  change |(0:ℝ)-0| ≤ _
  norm_num [Certificate.slope]

theorem marked_slope_of_central (h : NodeIndex → ℝ)
    (hL : ∀ k : TriangleIndex, ∀ x y, |markedHeight h (.inl k) x-markedHeight h (.inl k) y| ≤
      (Certificate.slope:ℝ)*dist x y) (i : FacetIndex) (x y : Ambient 2) :
    |markedHeight h i x-markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y := by
  rcases i with i | i
  · exact hL i x y
  · exact ring_slope h i x y

/-- The flat ring has no parent height. Its Whitney clearance controls
the exact horizontal distance to each parent wall. -/
theorem ring_window_half_pyramid (h : NodeIndex → ℝ) (i : Fin 4 × Bool) {q : Square}
    (hq : q ∈ catalog h (.inr i)) {z : Ambient 3} (hz : z ∈ window h (.inr i) q)
    (j : Fin 2) : |z.ofLp 2| < (Certificate.b:ℝ)*(1/2-|z.ofLp j.castSucc|) := by
  have hInterior := window_projects_inside h (.inr i) hq (ring_slope h i) hz
  obtain ⟨v,hv,rfl⟩ := hz
  let a := firstVertex (.inr i)
  let x := dropLast v
  let e := planarChart (0 : Ambient 2 →ᵃ[ℝ] ℝ) a
  let z := frameAt (0 : Ambient 2 →ᵃ[ℝ] ℝ) a v
  have hproj : e x = dropLast z := by
    rw [← dropLast_graphLift (0 : Ambient 2 →ᵃ[ℝ] ℝ) (e x)]
    change dropLast (graphLift 0 (planarChart 0 a (dropLast v))) = dropLast (frameAt 0 a v)
    rw [← frame_aligned,flat_frameAt,flat_frameAt]
    apply WithLp.ofLp_injective
    funext k
    change (planeEmbed a).ofLp k.castSucc+(planeEmbed (dropLast v)).ofLp k.castSucc =
      (planeEmbed a).ofLp k.castSucc+v.ofLp k.castSucc
    rw [planeEmbed_coord,planeEmbed_coord]
    rfl
  have hs : |(dropLast z).ofLp j| < 1/2 := ringInterior_inside_outer_square hInterior j
  obtain ⟨y,hy,hdy⟩ := exists_nearest_side j hs
  have hnot : e.symm y ∉ normalizedInterior h (.inr i) := by
    intro hy'
    change e (e.symm y) ∈ interior (ringCell i) at hy'
    rw [e.apply_symm_apply] at hy'
    exact (ne_of_lt (ringInterior_inside_outer_square hy' j)) hy
  have hx : x ∈ closedSquare 0 q := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hv)
  have hg : Maximal 0 (normalizedInterior h (.inr i)) q := hq
  have hclear := hg.1.2 x hx (e.symm y) hnot
  have hd := catalog_distance_isometry h (.inr i) x (e.symm y)
  change dist (graphLift 0 (e x)) (graphLift 0 (e (e.symm y))) = dist x (e.symm y) at hd
  rw [flat_graphLift,flat_graphLift,planeEmbed_isometry.dist_eq,e.apply_symm_apply,hproj,hdy] at hd
  rw [← hd] at hclear
  have hb : (Certificate.b:ℝ) = 1/10 := by norm_num [Certificate.b]
  have hhz : |z.ofLp 2| ≤ (Certificate.b:ℝ)*octadicScale q.level := by
    change |(frameAt 0 a v).ofLp 2| ≤ _
    rw [flat_frameAt,WithLp.ofLp_add,Pi.add_apply,planeEmbed_height,zero_add,hb]
    exact (intrinsicWindow_height hv).trans_eq (by ring)
  have hconst : (1:ℝ) < 10*Real.sqrt 3 := by
    have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hw := mul_lt_mul_of_pos_right hconst (octadicScale_pos q.level)
  rw [one_mul] at hw
  exact hhz.trans_lt (mul_lt_mul_of_pos_left (hw.trans_le hclear) (by rw [hb]; norm_num))

/-- Every oriented child window is contained in the full parent pyramid.
The central slopes and depths are the two input bounds on the rounded graph. -/
theorem window_subset_parent_pyramid (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i)
    (hL : ∀ k : TriangleIndex, ∀ x y, |markedHeight h (.inl k) x-markedHeight h (.inl k) y| ≤
      (Certificate.slope:ℝ)*dist x y)
    (depth : ∀ k : TriangleIndex, ∀ x ∈ triangleCell k, |markedHeight h (.inl k) x| ≤ 2*(Certificate.eps:ℝ)) :
    window h i q ⊆ SixFaces.horizontalPyramid := by
  intro z hz j
  have hhalf : |z.ofLp 2| < (Certificate.b:ℝ)*(1/2-|z.ofLp j.castSucc|) := by
    rcases i with i | i
    · exact central_window_half_pyramid h i hq (hL i) (depth i) hz j
    · exact ring_window_half_pyramid h i hq hz j
  have hb : (Certificate.b:ℝ) = 1/10 := by norm_num [Certificate.b]
  rw [hb] at hhalf
  have hnon : 0 ≤ |z.ofLp 2| := abs_nonneg _
  change |z.ofLp 2| < (1/5:ℝ)*(1/2-|z.ofLp j.castSucc|)
  linarith only [hhalf,hnon]

/-- The height of an affine triangle satisfies the bounds on its three nodes. -/
theorem central_depth_of_node_bounds (h : NodeIndex → ℝ) {d : ℝ}
    (hdepth : ∀ n, -d ≤ h n) (hzero : ∀ n, h n ≤ 0)
    (i : TriangleIndex) (x : Ambient 2) (hx : x ∈ triangleCell i) :
    |markedHeight h (.inl i) x| ≤ d := by
  have hup := triangleHeight_nonpos hzero hx
  have hlo := triangleHeight_nonpos (h := fun n => -d-h n)
    (fun n => sub_nonpos.mpr (hdepth n)) hx
  have shift : triangleHeight (fun n => -d - h n) i x = -d-triangleHeight h i x := by
    obtain ⟨i,j,b⟩ := i
    cases b
    · rw [triangleHeight_upper,triangleHeight_upper]
      ring
    · rw [triangleHeight_lower,triangleHeight_lower]
      ring
  rw [shift] at hlo
  change |triangleHeight h i x| ≤ d
  rw [abs_of_nonpos hup]
  linarith only [hlo]

/-- Exact upward rounding preserves the required R42 depth bound. -/
theorem rounded_central_depth (tapered : Ambient 2 → ℝ)
    (hdepth : ∀ x, -(2*(Certificate.eps:ℝ)) ≤ tapered x) (hzero : ∀ x, tapered x ≤ 0)
    (i : TriangleIndex) (x : Ambient 2) (hx : x ∈ triangleCell i) :
    |markedHeight (roundedNodeHeight tapered) (.inl i) x| ≤ 2*(Certificate.eps:ℝ) :=
  central_depth_of_node_bounds _ (fun n => (hdepth _).trans (roundedNodeHeight_bounds tapered n (hzero _)).1)
    (fun n => (roundedNodeHeight_bounds tapered n (hzero _)).2.2) i x hx

theorem rounded_window_subset_parent_pyramid (tapered : Ambient 2 → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog (roundedNodeHeight tapered) i)
    (hL : ∀ k : TriangleIndex, ∀ x y,
      |markedHeight (roundedNodeHeight tapered) (.inl k) x-markedHeight (roundedNodeHeight tapered) (.inl k) y|
        ≤ (Certificate.slope:ℝ)*dist x y)
    (hdepth : ∀ x, -(2*(Certificate.eps:ℝ)) ≤ tapered x) (hzero : ∀ x, tapered x ≤ 0) :
    window (roundedNodeHeight tapered) i q ⊆ SixFaces.horizontalPyramid :=
  window_subset_parent_pyramid _ i hq hL (rounded_central_depth tapered hdepth hzero)

/-- The child has the oriented facet frame, its own square center, and
exactly the exponent of the maximal octadic Whitney square. -/
noncomputable def windowPlacement (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) : OctadicPlacement :=
  ⟨frameAt (markedHeight h i) (firstVertex i) (planeEmbed (squareCenter 0 q)),
    frameEquiv (markedHeight h i),q.level⟩

theorem windowPlacement_apply (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) (x : Ambient 3) :
    (windowPlacement h i q).chart x =
      frameAt (markedHeight h i) (firstVertex i) ((intrinsicPlacement 0 q).chart x) := by
  change (windowPlacement h i q).place x =
    frameAt (markedHeight h i) (firstVertex i) ((intrinsicPlacement 0 q).place x)
  simp only [windowPlacement,OctadicPlacement.place,intrinsicPlacement,
    show (LinearIsometryEquiv.refl ℝ (Ambient 3)) x = x from rfl,frameAt,map_add,map_smul,add_assoc]

theorem window_eq_placement_image (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) :
    window h i q = (windowPlacement h i q).chart '' SixFaces.horizontalPyramid := by
  rw [window,image_image]
  congr 1
  funext x
  exact (windowPlacement_apply h i q x).symm

theorem windowPlacement_center (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) :
    markedHeight h i (dropLast (windowPlacement h i q).center) = (windowPlacement h i q).center.ofLp 2 := by
  simp only [windowPlacement,frame_aligned,dropLast_graphLift,graphLift_height]

theorem windowPlacement_inward_normal (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) (x : Ambient 3) :
    ((windowPlacement h i q).frame x).ofLp 2 -
      (markedHeight h i).linear (dropLast ((windowPlacement h i q).frame x)) =
      normalNorm (markedHeight h i)*x.ofLp 2 := by
  simp only [windowPlacement,frameEquiv_apply,affine_linear]
  have hr := frameLinear_residual (markedHeight h i) x
  change (frameLinear (markedHeight h i) x).ofLp 2 -
    (slopeX (markedHeight h i)*(frameLinear (markedHeight h i) x).ofLp 0 +
    slopeY (markedHeight h i)*(frameLinear (markedHeight h i) x).ofLp 1) = _
  linarith only [hr]

/-- The concrete rounded profile and maximal child placement satisfy
the one-facet conditions used by the chronological stage construction. -/
noncomputable def roundedLocalFacetGeometry (tapered : Ambient 2 → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog (roundedNodeHeight tapered) i)
    (hL : ∀ k : TriangleIndex, ∀ x y,
      |markedHeight (roundedNodeHeight tapered) (.inl k) x-markedHeight (roundedNodeHeight tapered) (.inl k) y|
        ≤ (Certificate.slope:ℝ)*dist x y)
    (hdepth : ∀ x, -(2*(Certificate.eps:ℝ)) ≤ tapered x) (hzero : ∀ x, tapered x ≤ 0)
    (hsupport : TaperedSupport tapered) :
    LocalFacetGeometry (roundedProfile tapered hzero hsupport) (windowPlacement (roundedNodeHeight tapered) i q) := by
  let h := roundedNodeHeight tapered
  let P := roundedProfile tapered hzero hsupport
  let k := profileIndex (.inl i)
  let s := windowPlacement h i q
  have hc : P.cell k = markedCell i := nodalProfile_cell _ _ _ _
  have hf : P.affineHeight k = markedHeight h i := by
    change profileAffineHeight h (profileIndex.symm (profileIndex (.inl i))) = profileAffineHeight h (.inl i)
    rw [profileIndex.symm_apply_apply]
  change LocalFacetGeometry P s
  refine ⟨k,?_,?_,?_,normalNorm (markedHeight h i),normalNorm_pos (markedHeight h i),?_⟩
  · rw [← window_eq_placement_image]
    exact rounded_window_subset_parent_pyramid tapered i hq hL hdepth hzero
  · intro x hx
    rw [hc]
    apply interior_subset
    apply window_projects_inside h i hq (marked_slope_of_central h hL i)
    rw [window_eq_placement_image]
    exact ⟨x,hx,rfl⟩
  · rw [hf]
    exact windowPlacement_center h i q
  · rw [hf]
    exact windowPlacement_inward_normal h i q

/-- On each actual oriented child window the old parent cap is exactly
the open upward half-window of the child chart. -/
theorem rounded_cap_inter_window (tapered : Ambient 2 → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog (roundedNodeHeight tapered) i)
    (hL : ∀ k : TriangleIndex, ∀ x y,
      |markedHeight (roundedNodeHeight tapered) (.inl k) x-markedHeight (roundedNodeHeight tapered) (.inl k) y|
        ≤ (Certificate.slope:ℝ)*dist x y)
    (hdepth : ∀ x, -(2*(Certificate.eps:ℝ)) ≤ tapered x) (hzero : ∀ x, tapered x ≤ 0)
    (hsupport : TaperedSupport tapered) :
    graphCap (roundedProfile tapered hzero hsupport) ∩ window (roundedNodeHeight tapered) i q =
      (windowPlacement (roundedNodeHeight tapered) i q).chart '' oldFluid := by
  let localGeom := roundedLocalFacetGeometry tapered i hq hL hdepth hzero hsupport
  rw [window_eq_placement_image]
  exact graphCap_inter_chart_of_affineFacet _ _ localGeom.cell localGeom.nested localGeom.projected
    localGeom.center localGeom.normalScale_pos localGeom.normal

end ABG4.OrientedFacetWindows
