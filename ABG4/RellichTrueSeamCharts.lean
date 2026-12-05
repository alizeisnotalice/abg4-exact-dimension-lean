module

public import ABG4.RellichLocalEpigraphWedge
public import ABG4.RellichSeamTubeGeometry

/-!
# Actual local wedge charts for a finite affine cap
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function InnerProductSpace Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Periodic
open scoped InnerProductSpace Topology

noncomputable section

/-- The unit longitudinal vector represented by a rigid wedge chart. -/
def wedgeAxisDirection (e : WedgePoint ≃ᵃⁱ[ℝ] Space) : Space :=
  e.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℂ),(1 : ℝ)))

theorem norm_wedgeAxisDirection (e : WedgePoint ≃ᵃⁱ[ℝ] Space) : ‖wedgeAxisDirection e‖ = 1 := by
  rw [wedgeAxisDirection,LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  norm_num

/-- Translating along its unit axis stays on the same physical line. -/
theorem wedgeChartAxis_shift (e : WedgePoint ≃ᵃⁱ[ℝ] Space) {c : Space}
    (hc : c ∈ wedgeChartAxis e) (t : ℝ) :
    c+t•wedgeAxisDirection e ∈ wedgeChartAxis e := by
  obtain ⟨s,rfl⟩ := hc
  let a : WedgePoint := WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))
  have hs : (t•a + WithLp.toLp 2 ((0 : ℂ),s)) = WithLp.toLp 2 ((0 : ℂ),t+s) := by
    apply WithLp.ofLp_injective
    exact Prod.ext (by simp [a,smul_eq_mul]) (by simp [a,smul_eq_mul])
  refine ⟨t+s,?_⟩
  have h := e.map_vadd (WithLp.toLp 2 ((0 : ℂ),s)) (t•a)
  change e (t•a+WithLp.toLp 2 ((0 : ℂ),s)) =
    e.linearIsometryEquiv (t•a) + e (WithLp.toLp 2 ((0 : ℂ),s)) at h
  rw [hs,map_smul] at h
  exact h.trans (add_comm _ _)

private theorem dropLast_dist_le_physical (x y : Space) :
    dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two,Fin.sum_univ_three]
  change (x 0-y 0)^2+(x 1-y 1)^2 ≤
    (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem horizontalLayer_height_dropLast_eq (x : Space) :
    horizontalLayer (planarHeight (n := 2) x) (dropLast x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Every regular true seam point in a compact set has an exact centered
physical wedge chart on a ball of radius proportional to its capped
distance to the finite junctions. The axis is one of the fixed marked
physical lines and agrees locally with the actual graph seam. -/
theorem capProfile_uniform_wedgeChart_of_trueSeam
    (P : CapProfile)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (axes : CapProfilePhysicalSeamIndex P → WedgePoint ≃ᵃⁱ[ℝ] Space)
    (hAxes : ∀ i, wedgeChartAxis (axes i) = (capProfilePhysicalSeam P i).carrier)
    {D O K : Set Space} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hGraph : ∀ y ∈ O, y ∈ D ↔ P.height (dropLast y) < planarHeight (n := 2) y) :
    ∃ k > 0, k ≤ 1 ∧ ∀ c ∈ K, c ∈ capProfileTrueGraphSeams P →
      dropLast c ∉ capProfileAffineJunctions P →
      let r := k * lineJunctionRadius (capProfileAffineJunctions P) (dropLast c)
      0 < r ∧ ball c (4*r) ⊆ O ∧
        ∃ (i : CapProfilePhysicalSeamIndex P) (θ : ℝ) (e : WedgePoint ≃ᵃⁱ[ℝ] Space),
          c ∈ (capProfilePhysicalSeam P i).carrier ∧
          0 < θ ∧ θ ≤ 3*Real.pi/4 ∧ e 0 = c ∧
          (∀ t : ℝ, e (WithLp.toLp 2 ((0 : ℂ),t)) = c+t•wedgeAxisDirection (axes i)) ∧
          (∀ t : ℝ, |t| < 4*r → c+t•wedgeAxisDirection (axes i) ∈ capProfileTrueGraphSeams P) ∧
          (∀ x, e x ∈ ball c (4*r) →
            (e x ∈ D ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < θ)) ∧
          (∀ x, e x ∈ ball c (4*r) →
            ‖x.fst‖ * Real.cos θ = x.fst.re → e x ∉ D) := by
  obtain ⟨β,hβ,hDisk⟩ := capProfile_uniform_min_or_max_on_seam_disk P
  obtain ⟨ε,hε,hεO⟩ := hK.exists_cthickening_subset_open hO hKO
  let k := min 1 (min (β/4) (ε/4))
  have hk : 0 < k := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hkβ : k ≤ β/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hkε : k ≤ ε/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k,hk,hk₁,?_⟩
  intro c hc hcS hcJ r
  let p := dropLast c
  let J := capProfileAffineJunctions P
  let d := lineJunctionRadius J p
  have hd₁ : d ≤ 1 := lineJunctionRadius_le_one J p
  have hd : 0 < d := lineJunctionRadius_pos (finite_capProfileAffineJunctions P).isClosed hcJ
  have hr : 0 < r := mul_pos hk hd
  have hrβ : 4*r ≤ β*d := by dsimp [r,d,p,J]; nlinarith [mul_le_mul_of_nonneg_right hkβ hd.le]
  have hrε : 4*r ≤ ε := by
    have hh : r ≤ k := mul_le_of_le_one_right hk.le hd₁
    linarith
  have hBall : ball c (4*r) ⊆ O := fun x hx ↦
    hεO (mem_cthickening_of_dist_le x c ε K hc ((mem_ball.mp hx).le.trans hrε))
  obtain ⟨j,hj⟩ := mem_iUnion.mp hcS.2
  have hpL := dropLast_mem_coincidence_of_mem_physicalSeam P j hj
  obtain ⟨_,a,b,ha,hb,hASide,hBSide,hMinMax⟩ :=
    hDisk j.1.val.1 j.1.val.2 j.1.property.1 p hpL hcJ
  let i : CapProfilePhysicalSeamIndex P := (j.1,a)
  let v := wedgeAxisDirection (axes i)
  let f := P.affineHeight a
  let g := P.affineHeight b
  have hcHeight := planarHeight_eq_of_mem_capProfileTrueGraphSeams P hcS
  have hfc : planarHeight (n := 2) c = f p := hcHeight.trans ha.symm
  have hgc : planarHeight (n := 2) c = g p := hcHeight.trans hb.symm
  have hci : c ∈ (capProfilePhysicalSeam P i).carrier := by
    rw [capProfilePhysicalSeam_carrier]
    exact ⟨p,hpL,by
      change horizontalLayer (f p) p = c
      rw [← hfc]
      exact horizontalLayer_height_dropLast_eq c⟩
  have hciAx : c ∈ wedgeChartAxis (axes i) := by rw [hAxes]; exact hci
  have hv : ‖v‖ = 1 := norm_wedgeAxisDirection (axes i)
  have hSegment (t : ℝ) (ht : |t| < 4*r) :
      (c+t•v ∈ capProfileTrueGraphSeams P) ∧
        planarHeight (n := 2) (c+t•v) = f (dropLast (c+t•v)) ∧
        planarHeight (n := 2) (c+t•v) = g (dropLast (c+t•v)) := by
    let z := c+t•v
    have hzAx : z ∈ wedgeChartAxis (axes i) := wedgeChartAxis_shift (axes i) hciAx t
    have hzCar : z ∈ (capProfilePhysicalSeam P i).carrier := by rwa [hAxes] at hzAx
    have hzDist : dist z c = |t| := by
      rw [dist_eq_norm,show z-c = t•v from by dsimp [z]; abel,norm_smul,hv,mul_one,Real.norm_eq_abs]
    have hpB : dropLast z ∈ ball p (β*d) :=
      (dropLast_dist_le_physical z c).trans_lt ((lt_of_eq_of_lt hzDist ht).trans_le hrβ)
    have hpZ := dropLast_mem_coincidence_of_mem_physicalSeam P i hzCar
    have hEqual := (mem_capProfileCoincidence P j.1.val.1 j.1.val.2 (dropLast z)).mp hpZ
    have hzH : planarHeight (n := 2) z = f (dropLast z) := by
      rw [capProfilePhysicalSeam_carrier] at hzCar
      obtain ⟨y,_,hy⟩ := hzCar
      rw [← hy,dropLast_capProfileMarkGraph]
      change planarHeight (n := 2) (horizontalLayer (f y) y) = f y
      exact horizontalLayer_height _ _
    have hfP : P.height (dropLast z) = f (dropLast z) := hASide ⟨hpB,hEqual.symm.le⟩
    have hgP : P.height (dropLast z) = g (dropLast z) := hBSide ⟨hpB,hEqual.le⟩
    exact ⟨⟨hzH.trans hfP.symm,mem_iUnion.mpr ⟨i,hzCar⟩⟩,hzH,hzH.trans (hfP.symm.trans hgP)⟩
  have hfV : ⟪physicalGraphNormal (physicalAffineSlope f),v⟫_ℝ = 0 := by
    have h := (hSegment r (by rw [abs_of_pos hr]; linarith)).2.1
    have he := physical_graph_normal_pairing f (c+r•v) c hfc
    rw [h,sub_self,show c+r•v-c = r•v by abel,inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left hr.ne'
  have hgV : ⟪physicalGraphNormal (physicalAffineSlope g),v⟫_ℝ = 0 := by
    have h := (hSegment r (by rw [abs_of_pos hr]; linarith)).2.2
    have he := physical_graph_normal_pairing g (c+r•v) c hgc
    rw [h,sub_self,show c+r•v-c = r•v by abel,inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left hr.ne'
  have hh (x : Space) (hx : x ∈ ball c (4*r)) : dropLast x ∈ ball p (β*d) :=
    (dropLast_dist_le_physical x c).trans_lt ((mem_ball.mp hx).trans_le hrβ)
  rcases hMinMax with hMin | hMax
  · have hD (x : Space) (hx : x ∈ ball c (4*r)) : x ∈ D ↔
        (if true then min (f (dropLast x)) (g (dropLast x))
         else max (f (dropLast x)) (g (dropLast x))) < planarHeight (n := 2) x := by
      simpa only [ite_true,hMin (hh x hx)] using hGraph x (hBall hx)
    obtain ⟨θ,e,hθ₀,hθ,he,hAxis,hChart,hWall⟩ :=
      exists_centered_wedgeChart_of_local_epigraph (hSlope a) (hSlope b)
        hv hfV hgV hfc hgc true hD
    exact ⟨hr,hBall,i,θ,e,hci,hθ₀,hθ,he,hAxis,fun t ht ↦ (hSegment t ht).1,hChart,hWall⟩
  · have hD (x : Space) (hx : x ∈ ball c (4*r)) : x ∈ D ↔
        (if false then min (f (dropLast x)) (g (dropLast x))
         else max (f (dropLast x)) (g (dropLast x))) < planarHeight (n := 2) x := by
      simpa only [Bool.false_eq_true,ite_false,hMax (hh x hx)] using hGraph x (hBall hx)
    obtain ⟨θ,e,hθ₀,hθ,he,hAxis,hChart,hWall⟩ :=
      exists_centered_wedgeChart_of_local_epigraph (hSlope a) (hSlope b)
        hv hfV hgV hfc hgc false hD
    exact ⟨hr,hBall,i,θ,e,hci,hθ₀,hθ,he,hAxis,fun t ht ↦ (hSegment t ht).1,hChart,hWall⟩

#print axioms capProfile_uniform_wedgeChart_of_trueSeam

end
end ABG4.Rellich
