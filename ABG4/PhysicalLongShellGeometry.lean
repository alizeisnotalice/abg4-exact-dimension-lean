module

public import ABG4.MixedPhaseGeometryIntegration
public import ABG4.PhysicalLongLag
public import ABG4.CoarseCone
public import ABG4.UpperFluxCutoff

@[expose] public section

namespace ABG4.PhysicalLongLag

open Harmonic Metric Set PhysicalStage PhysicalAge MixedPhaseGeometry SixFaces PhysicalMixedLayout
  RoundedGenerator OctadicWhitney

noncomputable section

private theorem coneSector_of_slope {x a : Ambient 3}
    (hSlope : -(13/16 : ℝ) * dist (dropLast x) (dropLast a) ≤ (x-a).ofLp 2) :
    x ∈ Cone.coneSector a := by
  by_cases he : x = a
  · simp [Cone.coneSector, he]
  let r := dist x a
  let h := dist (dropLast x) (dropLast a)
  let z := (x-a).ofLp 2
  have hr : 0 < r := dist_pos.mpr he
  have hsq : r^2 = z^2+h^2 := by
    dsimp only [r, z, h]
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 (dropLast x) (dropLast a),
      Fin.sum_univ_three, Fin.sum_univ_two]
    change dist (x.ofLp 0) (a.ofLp 0)^2+dist (x.ofLp 1) (a.ofLp 1)^2+
      dist (x.ofLp 2) (a.ofLp 2)^2 = (x.ofLp 2-a.ofLp 2)^2+
        (dist (x.ofLp 0) (a.ofLp 0)^2+dist (x.ofLp 1) (a.ofLp 1)^2)
    simp only [Real.dist_eq, sq_abs]
    ring
  obtain ⟨hlo,hhi⟩ := Cone.angle_from_slope (show 0 ≤ h from dist_nonneg) hr hsq hSlope
  have hUpper : z / r ≤ 1 := by
    have hh := (le_div_iff₀ (show (0:ℝ) < 41/25 by norm_num)).mp hlo
    linarith
  have hLower : -(16/25 : ℝ) ≤ z / r := by
    have hh := (div_le_one (show (0:ℝ) < 41/25 by norm_num)).mp hhi
    linarith
  exact ⟨(le_div_iff₀ hr).mp hLower, (div_le_one hr).mp hUpper⟩

private theorem chart_frame_sub (Q : OctadicPlacement) (x y : Ambient 3) :
    Q.frame.symm x - Q.frame.symm y =
      octadicScale Q.exponent • (Q.chart.symm x - Q.chart.symm y) := by
  let u := Q.chart.symm x
  let v := Q.chart.symm y
  change Q.frame.symm x - Q.frame.symm y = octadicScale Q.exponent • (u-v)
  have hx : Q.place u = x := Q.chart.apply_symm_apply x
  have hy : Q.place v = y := Q.chart.apply_symm_apply y
  rw [← hx, ← hy]
  simp only [OctadicPlacement.place, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply,
    add_sub_add_left_eq_sub, smul_sub]

private theorem physicalGap_lt_mem_cone {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x a : Ambient 3)
    (hg : C.physicalGap a < C.physicalGap x) :
    C.chart.frame.symm x ∈ Cone.coneSector (C.chart.frame.symm a) := by
  let Q := C.chart
  let L := Q.frame.symm
  let u := Q.chart.symm x
  let v := Q.chart.symm a
  let w := octadicScale Q.exponent
  have hw : 0 < w := octadicScale_pos _
  change w*(v.ofLp 2-C.height (dropLast v)) < w*(u.ofLp 2-C.height (dropLast u)) at hg
  have hg' := (mul_lt_mul_iff_of_pos_left hw).mp hg
  have hSlope : -(13/16:ℝ)*dist (dropLast u) (dropLast v) ≤ u.ofLp 2-v.ofLp 2 := by
    have hLip := (abs_le.mp (C.slope (dropLast u) (dropLast v))).1
    norm_num [Certificate.slope] at hLip
    linarith only [hLip, hg']
  have hsub : L x-L a = w • (u-v) := chart_frame_sub Q x a
  have hvert : (L x-L a).ofLp 2 = w*(u.ofLp 2-v.ofLp 2) :=
    congrArg (fun y : Ambient 3 ↦ y.ofLp 2) hsub
  have hbase : dist (dropLast (L x)) (dropLast (L a)) = w*dist (dropLast u) (dropLast v) := by
    have hb : dropLast (L x) - dropLast (L a) = w • (dropLast u-dropLast v) :=
      congrArg (@dropLast 2) hsub
    simp only [dist_eq_norm, hb, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  apply coneSector_of_slope
  rw [hbase,hvert]
  calc
    _ = w * (-(13/16:ℝ)*dist (dropLast u) (dropLast v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSlope hw.le

set_option maxHeartbeats 600000 in
/-- The literal finite or limiting graph comparison gives the translated
cone needed by the Brownian 24-level return estimate. The apex is moved
down by exactly \(2^{-78}R\) in the physical local frame. -/
theorem shellCone_of_bilateralGraph_exact_apex {D : Set (Ambient 3)} {z : Ambient 3}
    (hD : IsOpen D) (hz : z ∈ frontier D) {R : ℝ} (hR : 0 < R)
    (M : BilateralGraphModel D z R) :
    ∃ a ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
      dist z a = (2:ℝ)⁻¹^78*R ∧ D ∩ ball z R ⊆ L ⁻¹' Cone.coneSector (L a) := by
  let C := M.graph
  let Q := C.chart
  let L := Q.frame.symm
  let δ := (2:ℝ)⁻¹^78*R
  let a := C.verticalShift z (-δ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdist : dist z a = δ := by
    rw [LocalGraphChart.verticalShift_dist, abs_neg, abs_of_pos hδ]
  have hZA : dist z a ≤ R*octadicScale 24 := by
    rw [hdist]
    have hh : (2:ℝ)⁻¹^78 ≤ octadicScale 24 := by norm_num [octadicScale]
    exact (mul_le_mul_of_nonneg_right hh hR.le).trans_eq (mul_comm _ _)
  have hAball : a ∈ ball z (90*R) := by
    have hS : octadicScale 24 < 1 := by norm_num [octadicScale]
    rw [mem_ball, dist_comm, hdist]
    exact (hdist ▸ hZA).trans_lt
      ((mul_lt_mul_of_pos_left hS hR).trans_le (by linarith))
  have haGap : C.physicalGap a ≤ -δ := by
    rw [LocalGraphChart.verticalShift_gap]
    linarith only [(M.center_gap hD hR hz).2]
  have ha : a ∉ D := by
    intro h
    have hh : -δ < C.physicalGap a := by
      simpa only [δ, neg_mul] using M.local_gap_small hR hAball h
    exact (not_lt_of_ge haGap) hh
  refine ⟨a,ha,L,hdist,?_⟩
  rintro x ⟨hxD,hxB⟩
  have hxB' : x ∈ ball z (90*R) := ball_subset_ball (by linarith) hxB
  have hg : C.physicalGap a < C.physicalGap x := haGap.trans_lt (by
    simpa only [δ, neg_mul] using M.local_gap_small hR hxB' hxD)
  exact physicalGap_lt_mem_cone C x a hg

theorem shellCone_of_bilateralGraph {D : Set (Ambient 3)} {z : Ambient 3}
    (hD : IsOpen D) (hz : z ∈ frontier D) {R : ℝ} (hR : 0 < R)
    (M : BilateralGraphModel D z R) : ShellCone D z R := by
  obtain ⟨a,ha,L,hd,hCone⟩ := shellCone_of_bilateralGraph_exact_apex hD hz hR M
  refine ⟨a,ha,L,?_,hCone⟩
  rw [hd]
  have hh : (2:ℝ)⁻¹^78 ≤ octadicScale 24 := by norm_num [octadicScale]
  exact (mul_le_mul_of_nonneg_right hh hR.le).trans_eq (mul_comm _ _)

theorem actual_mixed_shellCone_exact_apex {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {r : ℝ} (hr : 0 < r) :
    ∃ a ∉ horizontalRoot (mixedGraft B p), ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
      dist z a = (2:ℝ)⁻¹^78*r ∧
        horizontalRoot (mixedGraft B p) ∩ ball z r ⊆ L ⁻¹' Cone.coneSector (L a) := by
  obtain ⟨M⟩ := actual_limiting_bilateral_graph B p hz hr
  exact shellCone_of_bilateralGraph_exact_apex (mixedGraft_topology B p).2.2.2.1 hz hr M

/-- Every exterior return shell of the actual mixed or homogeneous root
has the concrete angular certificate, at every physical scale. -/
theorem actual_mixed_shellCone {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {r : ℝ} (hr : 0 < r) : ShellCone (horizontalRoot (mixedGraft B p)) z r := by
  obtain ⟨M⟩ := actual_limiting_bilateral_graph B p hz hr
  exact shellCone_of_bilateralGraph (mixedGraft_topology B p).2.2.2.1 hz hr M

theorem actual_mixed_hasExteriorCorkscrews {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (p : ℝ) : HasExteriorCorkscrews (horizontalRoot (mixedGraft B p)) := by
  refine ⟨1/8,by norm_num,fun z hz ↦ ⟨1,zero_lt_one,?_⟩⟩
  intro r hr _
  obtain ⟨_,y,_,hY⟩ := actual_limiting_corkscrews B p hz hr
  have hcenter := hY (mem_ball_self (show 0 < r/8 by positivity))
  refine ⟨y,(mem_ball.mp hcenter.2).le,fun u hu ↦ ?_⟩
  have hBall : u ∈ ball y (r/8) := by simpa only [div_eq_mul_inv,one_mul,mul_comm r] using hu
  exact fun huD ↦ (hY hBall).1 (subset_closure huD)

/-- The Brownian profile has the specified long-shell decay on the
actual mixed root once it is bounded on the enclosing ball. -/
theorem actual_mixed_longShell_decay {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (p : ℝ) {z : Ambient 3}
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p))) (j : ℕ)
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (outer : ∀ x ∈ closedBall z (8*r), planarFluxPotential (horizontalRoot (mixedGraft B p)) x ≤ A) :
    ∀ x ∈ closedBall z (8*longScale j r),
      planarFluxPotential (horizontalRoot (mixedGraft B p)) x ≤
        (Certificate.theta : ℝ)^((j-4)/24)*A := by
  let G := mixedGraft B p
  let D := horizontalRoot G
  have hTop := mixedGraft_topology B p
  have hD : IsOpen D := hTop.2.2.2.1
  have hG : G ⊆ horizontalPyramid := hTop.1
  obtain ⟨_,y,_,hy⟩ := actual_limiting_corkscrews B p hz zero_lt_one
  have hyC : y ∈ (closure D)ᶜ :=
    (hy (mem_ball_self (show 0 < (1:ℝ)/8 by norm_num))).1
  have hDC : Dᶜ.Nonempty := ⟨y,fun h ↦ hyC (subset_closure h)⟩
  apply profile_decay_at_long_scale hD hDC subset_union_left (horizontalRoot_bounded_below hG)
    (continuous_rootProfile_of_exteriorCorkscrews hG hD (actual_mixed_hasExteriorCorkscrews B p))
    z j hr hA outer
  intro k _
  apply actual_mixed_shellCone B p hz
  unfold shellRadius longScale octadicScale
  positivity

/-- Long-age site charge on the actual rounded construction. The geometric
cover, the cutoff and each of the cones are constructed in the proof. -/
theorem actual_mixed_long_site_charge {tapered : Ambient 2 → ℝ}
    (G : GeneratorBounds tapered) (p : ℝ) (Q : OctadicPlacement)
    {j : ℕ} (hj : 4 ≤ j) {A hit : Set (Ambient 3)}
    (late : hit ⊆ (frontier (horizontalRoot (mixedGraft G p)) ∩
      closedBall Q.center (4*octadicScale Q.exponent)) ∩
        lateChildWindows (roundedNodeHeight tapered) Q j)
    {B value : ℝ} (hB : 0 ≤ B) (hVal : 0 ≤ value)
    (outer : ∀ x ∈ closedBall Q.center (12*octadicScale Q.exponent),
      planarFluxPotential (horizontalRoot (mixedGraft G p)) x ≤ B)
    (carleson : B ≤ (2:ℝ)^(3840+14*128)*value)
    (lower : octadicScale Q.exponent/640*value ≤ (horizontalRootMeasure (mixedGraft G p)).real A) :
    (horizontalRootMeasure (mixedGraft G p)).real hit ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure (mixedGraft G p)).real A := by
  let V := mixedGraft G p
  let D := horizontalRoot V
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  have hG : V ⊆ horizontalPyramid := (mixedGraft_topology G p).1
  have hD : IsOpen D := (mixedGraft_topology G p).2.2.2.1
  have hDC : Dᶜ.Nonempty := by
    refine ⟨horizontalLayer (-1) (0:Ambient 2),?_⟩
    intro h
    have hh := horizontalRoot_bounded_below hG _ h
    change -(1/10:ℝ) ≤ (-1:ℝ) at hh
    norm_num at hh
  have hCont := continuous_rootProfile_of_exteriorCorkscrews hG hD
    (actual_mixed_hasExteriorCorkscrews G p)
  have slope (i : TriangleIndex) (x : Ambient 2) (hx : x ∈ triangleCell i)
      (y : Ambient 2) (hy : y ∈ triangleCell i) :
      |(roundedProfile tapered G.nonpos G.support).height x -
        (roundedProfile tapered G.nonpos G.support).height y| ≤ (13/16:ℝ)*dist x y := by
    rw [roundedProfile_height_triangle tapered G.nonpos G.support hx,
      roundedProfile_height_triangle tapered G.nonpos G.support hy]
    simpa [Certificate.slope, markedHeight, profileAffineHeight] using G.centralSlope i x y
  let curves := roundedProfileGroupedCurves_of_triangle_slopes Q tapered G.nonpos G.support slope
  refine physical_long_site_charge hG hD hDC hCont curves hj late hB hVal outer carleson lower ?_ ?_
  · intro z _
    exact upperFluxCutoff_nonempty z _ (mul_pos (by norm_num) (mul_pos (octadicScale_pos _) ht))
  · intro z hz k _
    apply actual_mixed_shellCone G p hz.1
    unfold shellRadius longScale octadicScale
    positivity

end

end ABG4.PhysicalLongLag
