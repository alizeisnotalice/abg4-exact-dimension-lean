module

public import ABG4.MixedHighStageArea
public import ABG4.ConcreteChildSeams
public import ABG4.RellichPhysicalAffineSeams
public import Harmonic.AffineFaceFlux
import ABG4.BrownianAffineReflection

@[expose] public section

namespace ABG4.MixedHighStageTraceGeometry

open ABG4.Rellich ABG4.Periodic Filter Harmonic MeasureTheory Metric MixedHighGridCoupling
open MixedPhaseGeometry OctadicWhitney OrganizedSites PhysicalMixedLayout PhysicalStage
open RoundedGenerator Set SixFaces
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- The exact, inward-oriented halfspace chart around a regular stage point. -/
def AffineFaceAt (D : Set (Ambient 3)) (z : Ambient 3) : Prop :=
  ∃ (r : ℝ) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3), 0 < r ∧
    ∀ x ∈ ball z r, x ∈ D ↔ 0 < ⟪x - z, affineFaceNormal L⟫_ℝ

private theorem projection_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem affine_difference (f : Ambient 2 →ᵃ[ℝ] ℝ) (x y : Ambient 2) : f x-f y =
    slopeX f * (x.ofLp 0-y.ofLp 0) + slopeY f * (x.ofLp 1-y.ofLp 1) := by
  have lin (z : Ambient 2) : f.linear z = slopeX f*z.ofLp 0 + slopeY f*z.ofLp 1 := by
    have h : z = z.ofLp 0 • point 1 0 + z.ofLp 1 • point 0 1 := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> norm_num [point] <;> rfl
    conv_lhs => rw [h]
    simp only [map_add,map_smul,smul_eq_mul,slopeX,slopeY]
    ring
  have aff (z : Ambient 2) : f z = slopeX f*z.ofLp 0 + slopeY f*z.ofLp 1 + f 0 := by
    simpa only [vadd_eq_add,add_zero,lin] using f.map_vadd (0 : Ambient 2) z
  rw [aff x,aff y]
  ring

private theorem affineHalf_of_local_graph {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (G : LocalGraphChart D z r) (hr : 0 < r) (hD : IsOpen D) (hz : z ∈ frontier D)
    {a : Ambient 2 →ᵃ[ℝ] ℝ} {s : ℝ} (hs : 0 < s)
    (hA : EqOn G.height a (ball (dropLast (G.chart.chart.symm z)) s)) :
    AffineFaceAt D z := by
  let v := G.chart.chart.symm z
  let w := octadicScale G.chart.exponent
  have hw : 0 < w := octadicScale_pos _
  have hGap : G.physicalGap z = 0 := by
    apply le_antisymm
    · apply le_of_not_gt
      exact fun h => hz.2 (hD.interior_eq.symm ▸ (G.physicalGap_test (mem_ball_self hr)).mpr h)
    · by_contra! h
      let U := ball z r ∩ {x | G.physicalGap x < 0}
      have hU : IsOpen U := isOpen_ball.inter (isOpen_lt G.continuous_physicalGap continuous_const)
      obtain ⟨x,hx,hxU⟩ := (closure_inter_open_nonempty_iff hU).mp
        ⟨z,frontier_subset_closure hz,mem_ball_self hr,h⟩
      exact (not_lt_of_ge hxU.2.le) ((G.physicalGap_test hxU.1).mp hx)
  have hV : v.ofLp 2 = a (dropLast v) := by
    change w*(v.ofLp 2-G.height (dropLast v)) = 0 at hGap
    rw [hA (mem_ball_self hs)] at hGap
    exact sub_eq_zero.mp ((mul_eq_zero.mp hGap).resolve_left hw.ne')
  let n := OrientedFacetWindows.inwardNormal a
  have hn : ‖G.chart.frame n‖ = 1 := by
    rw [G.chart.frame.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg n) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, show ⟪n,n⟫_ℝ = 1 from OrientedFacetWindows.normal_inner_self a]
    norm_num
  obtain ⟨L,hL⟩ := exists_affineFaceNormal_eq hn
  refine ⟨min r (w*s), L, lt_min hr (mul_pos hw hs),?_⟩
  intro x hx
  let u := G.chart.chart.symm x
  have hU : G.chart.place u = x := G.chart.chart.apply_symm_apply x
  have hZ : G.chart.place v = z := G.chart.chart.apply_symm_apply z
  have hDist : dist x z = w*dist u v := calc
    _ = dist (G.chart.place u) (G.chart.place v) := congrArg₂ dist hU.symm hZ.symm
    _ = _ := G.chart.dist_place u v
  have hSmall : dropLast u ∈ ball (dropLast v) s := by
    apply mem_ball.mpr
    apply (projection_dist_le u v).trans_lt
    have hh := (mem_ball.mp hx).trans_le (min_le_right r (w*s))
    rw [hDist] at hh
    exact (mul_lt_mul_iff_right₀ hw).mp (by simpa only [mul_comm w] using hh)
  have hVec : x-z = w • G.chart.frame (u-v) := calc
    _ = G.chart.place u-G.chart.place v := congrArg₂ (fun a b => a-b) hU.symm hZ.symm
    _ = _ := by simp only [w,OctadicPlacement.place,add_sub_add_left_eq_sub,map_sub,smul_sub]
  rw [G.fluid x (ball_subset_ball (min_le_left _ _) hx),hA hSmall,hL,hVec,
    real_inner_smul_left,G.chart.frame.inner_map_map]
  have hInner : ⟪u-v,n⟫_ℝ = (OrientedFacetWindows.normalNorm a)⁻¹ *
      (u.ofLp 2-v.ofLp 2-(a (dropLast u)-a (dropLast v))) := by
    rw [show n = (OrientedFacetWindows.normalNorm a)⁻¹ • OrientedFacetWindows.normalVector a from rfl,
      real_inner_smul_right,OrientedFacetWindows.inner_coords,affine_difference]
    simp only [OrientedFacetWindows.normalVector,OrientedFacetWindows.vec_0,
      OrientedFacetWindows.vec_1,OrientedFacetWindows.vec_2]
    change (_ : ℝ)*( ((u.ofLp 0-v.ofLp 0)*(-slopeX a))+
      ((u.ofLp 1-v.ofLp 1)*(-slopeY a))+((u.ofLp 2-v.ofLp 2)*1)) =
      _*(u.ofLp 2-v.ofLp 2-(slopeX a*(u.ofLp 0-v.ofLp 0)+slopeY a*(u.ofLp 1-v.ofLp 1)))
    ring
  rw [hInner,mul_pos_iff_of_pos_left hw,mul_pos_iff_of_pos_left
    (inv_pos.mpr (OrientedFacetWindows.normalNorm_pos a)),hV]
  change a (dropLast u) < u.ofLp 2 ↔
    0 < u.ofLp 2-a (dropLast v)-(a (dropLast u)-a (dropLast v))
  constructor <;> intro hh <;> linarith only [hh]

def capProfileSeamSet (P : CapProfile) : Set (Ambient 3) :=
  ⋃ i : CapProfilePhysicalSeamIndex P, (capProfilePhysicalSeam P i).carrier

private theorem localSeams_lineCover (P : CapProfile) : CountableLineCover (capProfileSeamSet P) := by
  apply CountableLineCover.iUnion
  intro i
  let S := capProfilePhysicalSeam P i
  have hr : Module.finrank ℝ S.direction = 1 := finrank_capProfilePhysicalSeam P i
  obtain ⟨v,hv,hv₀⟩ := (S.direction.ne_bot_iff.mp
    (Submodule.isAtom_iff_finrank_eq_one.mpr hr).ne_bot)
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one hr hv hv₀
  apply (CountableLineCover.line S.base (S.base+v)).mono
  intro x hx
  apply mem_seamLine_iff.mpr
  change x-S.base ∈ S.direction at hx
  rwa [add_sub_cancel_left,← hs]

private theorem local_affine_of_offSeams (P : CapProfile) {v : Ambient 3}
    (hv : P.height (dropLast v) = v.ofLp 2) (hNot : v ∉ capProfileSeamSet P) :
    ∃ a : Ambient 2 →ᵃ[ℝ] ℝ, ∃ s > 0, EqOn P.height a (ball (dropLast v) s) := by
  have hCoin : ∀ i j, P.affineHeight i ≠ P.affineHeight j →
      dropLast v ∉ capProfileCoincidence P i j := by
    intro i j hij hEq
    obtain ⟨k,hk⟩ := P.exists_cell (dropLast v)
    let p : CapProfilePhysicalSeamIndex P := (⟨(i,j),hij,dropLast v,hEq⟩,k)
    apply hNot
    apply mem_iUnion.mpr
    refine ⟨p,?_⟩
    rw [capProfilePhysicalSeam_carrier]
    refine ⟨dropLast v,hEq,?_⟩
    change horizontalLayer (P.affineHeight k (dropLast v)) (dropLast v) = v
    rw [← P.height_eq hk,hv]
    ext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact horizontalLayer_height _ _
    · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) _ _ _
  obtain ⟨k,s,hs,he⟩ := capProfile_locally_affine_of_no_coincidence P _ hCoin
  exact ⟨P.affineHeight k,s,hs,he⟩

/-- A finite union of the transformed marked coincidence lines, covering
all changes of affine boundary plane in a finite stage. -/
def finiteStageSeams (B : GeneratorBounds t) (p : ℝ) (N : ℕ) : Set (Ambient 3) :=
  ⋃ j : Fin N, let a := (tree t p).site j
    a.placement.chart '' capProfileSeamSet (profileAt p (positiveProfile B) a.generation)

theorem finiteStageSeams_lineCover (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :
    CountableLineCover (finiteStageSeams B p N) := by
  apply CountableLineCover.iUnion
  intro j
  exact (localSeams_lineCover _).image (chartAffine _)

private theorem stageSeams_mono (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :
    finiteStageSeams B p N ⊆ finiteStageSeams B p (N+1) := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j.castSucc,hj⟩

private theorem siteChart_or_prior (B : GeneratorBounds t) (p : ℝ) (N : ℕ) (z : Ambient 3) :
    let a := (tree t p).site N
    let P := profileAt p (positiveProfile B) a.generation
    (∃ r > 0, ∀ x ∈ ball z r, x ∈ stage B p (N+1) ↔ x ∈ stage B p N) ∨
    (∃ r > 0, ∀ x ∈ ball z r, x ∈ stage B p (N+1) ↔
      P.height (dropLast (a.placement.chart.symm x)) < (a.placement.chart.symm x).ofLp 2) := by
  intro a P
  let r := octadicScale a.placement.exponent/160
  have hr : 0 < r := div_pos (octadicScale_pos _) (by norm_num)
  by_cases hAlt : ∃ x ∈ stage B p (N+1) \ stage B p N, x ∈ ball z r
  · obtain ⟨y,hy,hyB⟩ := hAlt
    right
    have hIn : ball z r ⊆ siteWindow a := by
      intro x hx
      apply physical_altered_strip_wall B p N hy
      apply mem_ball.mpr
      have h1 := mem_ball.mp hyB
      have h2 := mem_ball.mp hx
      rw [dist_comm y z] at h1
      dsimp [r] at h1 h2
      linarith only [dist_triangle x z y,h1,h2,octadicScale_pos a.placement.exponent]
    refine ⟨r,hr,fun x hx => ?_⟩
    have hnew := fluidStage_succ_inter_window p (positiveProfile B) (tree t p).site N
      (actual_stage_flat B p N)
    have hxW := hIn hx
    let u := a.placement.chart.symm x
    have he : a.placement.chart u = x := a.placement.chart.apply_symm_apply x
    have hu : u ∈ horizontalPyramid := by
      obtain ⟨v,hv,hv'⟩ := hxW
      exact a.placement.chart.injective (hv'.trans he.symm) ▸ hv
    constructor
    · intro hxD
      obtain ⟨v,hv,hv'⟩ := (show x ∈ siteCap p (positiveProfile B) a from hnew ▸ ⟨hxD,hxW⟩)
      have huv := a.placement.chart.injective (hv'.trans he.symm)
      change P.height (dropLast u) < u.ofLp 2
      exact huv ▸ (show P.height (dropLast v) < v.ofLp 2 from hv.2)
    · intro hxD
      have hu' : x ∈ siteCap p (positiveProfile B) a := ⟨u,⟨hu,hxD⟩,he⟩
      exact (show x ∈ stage B p (N+1) ∩ siteWindow a from hnew.symm ▸ hu').1
  · left
    refine ⟨r,hr,fun x hx => ⟨fun h => ?_,fun h => ?_⟩⟩
    · by_contra hn
      exact hAlt ⟨x,⟨h,hn⟩,hx⟩
    · exact fluidStage_monotone p (positiveProfile B) (tree t p).site (Nat.le_succ N) h

/-- Outside the finite union of actual seam lines, the physical stage is
locally exactly one open halfspace. This includes portions of the original plane. -/
theorem affineFaceAt_stage_off_seams (B : GeneratorBounds t) (p : ℝ) (N : ℕ)
    {z : Ambient 3} (hz : z ∈ frontier (stage B p N)) (hOff : z ∉ finiteStageSeams B p N) :
    AffineFaceAt (stage B p N) z := by
  induction N generalizing z with
  | zero =>
    let L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3 := LinearIsometryEquiv.refl ℝ _
    have hp : z.ofLp 2 = 0 := by
      have hNonpos : z.ofLp 2 ≤ 0 := by
        by_contra! h
        exact hz.2 ((fluidStage_open p (positiveProfile B) (tree t p).site 0).interior_eq.symm ▸ Or.inl h)
      have hNonneg : 0 ≤ z.ofLp 2 := by
        apply closure_minimal _ (isClosed_le continuous_const continuous_planarHeight)
          (frontier_subset_closure hz)
        change fluidStage p (positiveProfile B) (tree t p).site 0 ⊆ _
        rw [fluidStage_zero]
        exact fun x hx => hx.le
      exact le_antisymm hNonpos hNonneg
    refine ⟨1,L,one_pos,fun x _ => ?_⟩
    change x ∈ fluidStage p (positiveProfile B) (tree t p).site 0 ↔ _
    rw [fluidStage_zero]
    change 0 < x.ofLp 2 ↔ 0 < ⟪x-z,EuclideanSpace.basisFun (Fin 3) ℝ (Fin.last 2)⟫_ℝ
    rw [real_inner_comm,EuclideanSpace.basisFun_inner]
    change 0 < x.ofLp 2 ↔ 0 < x.ofLp 2-z.ofLp 2
    rw [hp,sub_zero]
  | succ N ih =>
    have hOpen := fluidStage_open p (positiveProfile B) (tree t p).site (N+1)
    rcases siteChart_or_prior B p N z with ⟨r,hr,h⟩ | ⟨r,hr,h⟩
    · have he : stage B p (N+1) ∩ ball z r = stage B p N ∩ ball z r := by
        ext x
        constructor
        · exact fun hx => ⟨(h x hx.2).mp hx.1,hx.2⟩
        · exact fun hx => ⟨(h x hx.2).mpr hx.1,hx.2⟩
      have hp : z ∈ frontier (stage B p N) := by
        have hh : z ∈ frontier (stage B p (N+1) ∩ ball z r) ∩ ball z r := by
          rw [frontier_inter_open_inter isOpen_ball]
          exact ⟨hz,mem_ball_self hr⟩
        rw [he,frontier_inter_open_inter isOpen_ball] at hh
        exact hh.1
      obtain ⟨s,L,hs,hL⟩ := ih hp (fun hu => hOff (stageSeams_mono B p N hu))
      exact ⟨min r s,L,lt_min hr hs,fun x hx =>
        (h x (ball_subset_ball (min_le_left _ _) hx)).trans
          (hL x (ball_subset_ball (min_le_right _ _) hx))⟩
    · let a := (tree t p).site N
      let P := profileAt p (positiveProfile B) a.generation
      let v := a.placement.chart.symm z
      let G : LocalGraphChart (stage B p (N+1)) z r :=
        ⟨a.placement,P.height,profileSlope_of_generatorBounds B p a.generation,h⟩
      have hg : P.height (dropLast v) = v.ofLp 2 := by
        have hOut : z ∉ stage B p (N+1) := fun hh => hz.2 (hOpen.interior_eq.symm ▸ hh)
        have hu : G.physicalGap z ≤ 0 := le_of_not_gt
          (fun hh => hOut ((G.physicalGap_test (mem_ball_self hr)).mpr hh))
        have hl : 0 ≤ G.physicalGap z := by
          by_contra! hn
          let V := ball z r ∩ {y | G.physicalGap y < 0}
          have hV : IsOpen V := isOpen_ball.inter (isOpen_lt G.continuous_physicalGap continuous_const)
          obtain ⟨y,hy,hyV⟩ := (closure_inter_open_nonempty_iff hV).mp
            ⟨z,frontier_subset_closure hz,mem_ball_self hr,hn⟩
          exact (not_lt_of_ge hyV.2.le) ((G.physicalGap_test hyV.1).mp hy)
        have hzero := le_antisymm hu hl
        change octadicScale a.placement.exponent * (v.ofLp 2-P.height (dropLast v)) = 0 at hzero
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (octadicScale_pos _).ne')).symm
      have ho : v ∉ capProfileSeamSet P := by
        intro hv
        apply hOff
        exact mem_iUnion.mpr ⟨(Fin.last N),v,hv,a.placement.chart.apply_symm_apply z⟩
      obtain ⟨f,s,hs,hf⟩ := local_affine_of_offSeams P hg ho
      exact affineHalf_of_local_graph G hr hOpen hz hs hf

end
end ABG4.MixedHighStageTraceGeometry
