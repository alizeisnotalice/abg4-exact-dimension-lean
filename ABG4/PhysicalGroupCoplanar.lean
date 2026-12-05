module

public import ABG4.PhysicalGroupParentBall

@[expose] public section
namespace ABG4.PhysicalGroupCoplanar
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces

private theorem flat_frameLinear (v : Ambient 3) :
    frameLinear (0 : Ambient 2 →ᵃ[ℝ] ℝ) v = v := by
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

/-- In a ring mark the physical upward and tangential axes precisely
match those of its parent. -/
theorem ring_frame_refl (h : NodeIndex → ℝ) (i : Fin 4 × Bool) (q : Square) :
    (windowPlacement h (.inr i) q).frame = LinearIsometryEquiv.refl ℝ (Ambient 3) := by
  ext v : 1
  change frameEquiv (0 : Ambient 2 →ᵃ[ℝ] ℝ) v = v
  rw [frameEquiv_apply,flat_frameLinear]

/-- The center of a ring mark lies on the parent's old plane. -/
theorem ring_center_height_zero (h : NodeIndex → ℝ) (i : Fin 4 × Bool) (q : Square) :
    (windowPlacement h (.inr i) q).center.ofLp 2 = 0 := by
  rw [← windowPlacement_center h (.inr i) q]
  rfl

theorem flat_center_height_zero (q : Square) :
    (intrinsicPlacement flatVertex q).center.ofLp 2 = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter flatVertex q).ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

/-- A full central child window has projection inside the literal rounded
profile collar, by the certified physical facet projection. -/
theorem central_window_inside_collar (h : NodeIndex → ℝ) (i : TriangleIndex) {q : Square}
    (hq : q ∈ catalog h (.inl i))
    (hL : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤ (Certificate.slope:ℝ)*dist x y)
    {y : Ambient 3} (hy : y ∈ window h (.inl i) q) (j : Fin 2) :
    |(dropLast y).ofLp j| < (Certificate.c:ℝ) :=
  triangleInterior_inside_collar (window_projects_inside h (.inl i) hq hL hy) j

/-- Any fluid added by the installed profile on or below the local old
plane is horizontally confined to the literal support collar. -/
theorem local_install_below_plane_inside_collar {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (g : ℕ) {y : Ambient 3}
    (hy : y ∈ graphCap (profileAt p (positiveProfile B) g)) (hBelow : y.ofLp 2 ≤ 0)
    (j : Fin 2) : |(dropLast y).ofLp j| < (Certificate.c:ℝ) := by
  have hH : (profileAt p (positiveProfile B) g).height (dropLast y) < y.ofLp 2 := hy.2
  by_cases hHigh : highLabel p g
  · rw [profileAt,ite_eq_left hHigh] at hH
    by_contra! hOut
    have hExterior : (dropLast y).ofLp 0 ≤ -(Certificate.c:ℝ) ∨
        (Certificate.c:ℝ) ≤ (dropLast y).ofLp 0 ∨
        (dropLast y).ofLp 1 ≤ -(Certificate.c:ℝ) ∨
        (Certificate.c:ℝ) ≤ (dropLast y).ofLp 1 := by
      obtain hNeg | hPos := le_abs'.mp hOut
      · fin_cases j
        · exact Or.inl hNeg
        · exact Or.inr (Or.inr (Or.inl hNeg))
      · fin_cases j
        · exact Or.inr (Or.inl hPos)
        · exact Or.inr (Or.inr (Or.inr hPos))
    rw [positiveProfile,roundedProfile_height_outer tapered B.nonpos B.support _ hExterior] at hH
    exact (not_lt_of_ge hBelow) hH
  · rw [profileAt,ite_eq_right hHigh,CapProfile.flat_height] at hH
    exact ((not_lt_of_ge hBelow) hH).elim

/-- A placement is coplanar in the reference chart when it leaves its
axes fixed and translates the center within its horizontal plane. -/
def Coplanar (Q : OctadicPlacement) : Prop :=
  Q.frame = LinearIsometryEquiv.refl ℝ (Ambient 3) ∧ Q.center.ofLp 2 = 0

theorem coplanar_intrinsic (q : Square) : Coplanar (intrinsicPlacement flatVertex q) :=
  ⟨rfl,flat_center_height_zero q⟩

theorem coplanar_ring (h : NodeIndex → ℝ) (i : Fin 4 × Bool) (q : Square) :
    Coplanar (windowPlacement h (.inr i) q) :=
  ⟨ring_frame_refl h i q,ring_center_height_zero h i q⟩

theorem coplanar_place_height {Q : OctadicPlacement} (hQ : Coplanar Q) (x : Ambient 3) :
    (Q.chart x).ofLp 2 = octadicScale Q.exponent*x.ofLp 2 := by
  change Q.center.ofLp 2+octadicScale Q.exponent*(Q.frame x).ofLp 2 = _
  rw [hQ.1,hQ.2,zero_add]
  rfl

theorem coplanar_place_coord {Q : OctadicPlacement} (hQ : Coplanar Q) (x : Ambient 3) (j : Fin 2) :
    (dropLast (Q.chart x)).ofLp j =
      (dropLast Q.center).ofLp j+octadicScale Q.exponent*(dropLast x).ofLp j := by
  change Q.center.ofLp j.castSucc+octadicScale Q.exponent*(Q.frame x).ofLp j.castSucc = _
  rw [hQ.1]
  rfl

theorem coplanar_child {A B : OctadicPlacement} (hA : Coplanar A) (hB : Coplanar B) :
    Coplanar (A.child B) := by
  refine ⟨?_,?_⟩
  · change B.frame.trans A.frame = _
    rw [hA.1,hB.1]
    rfl
  · change (A.chart B.center).ofLp 2 = 0
    rw [coplanar_place_height hA,hB.2,mul_zero]

/-- All placements along an unturned branch compose to an actual
coplanar chart. -/
theorem coplanar_foldl (A : OctadicPlacement) (hA : Coplanar A)
    (s : List OctadicPlacement) (hs : ∀ Q ∈ s, Coplanar Q) :
    Coplanar (s.foldl OctadicPlacement.child A) := by
  induction s generalizing A with
  | nil => exact hA
  | cons B s ih =>
    exact ih (A.child B) (coplanar_child hA (hs _ (List.mem_cons_self)))
      (fun Q hQ => hs Q (List.mem_cons_of_mem _ hQ))

/-- A coplanar descendant's old-plane and below-plane tests agree in the
reference chart. Its changed profile is confined to its exact embedded
lateral support collar. -/
theorem coplanar_install_inside_collar {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (g : ℕ) {Q : OctadicPlacement}
    (hQ : Coplanar Q) {z : Ambient 3}
    (hz : z ∈ Q.chart '' graphCap (profileAt p (positiveProfile B) g))
    (hBelow : z.ofLp 2 ≤ 0) (j : Fin 2) :
    |(dropLast z).ofLp j-(dropLast Q.center).ofLp j| <
      (Certificate.c:ℝ)*octadicScale Q.exponent := by
  obtain ⟨y,hy,rfl⟩ := hz
  rw [coplanar_place_height hQ] at hBelow
  have hY : y.ofLp 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hBelow (octadicScale_pos _)
  have hJ := local_install_below_plane_inside_collar B p g hy hY j
  rw [coplanar_place_coord hQ,add_sub_cancel_left,abs_mul,abs_of_pos (octadicScale_pos _),mul_comm]
  exact mul_lt_mul_of_pos_right hJ (octadicScale_pos _)

/-- A central turn confines its entire nested descendant region to the
collar of the last coplanar anchor. -/
theorem coplanar_central_window_inside_collar (h : NodeIndex → ℝ) (i : TriangleIndex)
    {r : Square} (hr : r ∈ catalog h (.inl i))
    (hL : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤ (Certificate.slope:ℝ)*dist x y)
    {Q : OctadicPlacement} (hQ : Coplanar Q) {z : Ambient 3}
    (hz : z ∈ Q.chart '' window h (.inl i) r) (j : Fin 2) :
    |(dropLast z).ofLp j-(dropLast Q.center).ofLp j| <
      (Certificate.c:ℝ)*octadicScale Q.exponent := by
  obtain ⟨y,hy,rfl⟩ := hz
  have hJ := central_window_inside_collar h i hr hL hy j
  rw [coplanar_place_coord hQ,add_sub_cancel_left,abs_mul,abs_of_pos (octadicScale_pos _),mul_comm]
  exact mul_lt_mul_of_pos_right hJ (octadicScale_pos _)

/-- The old-plane open footprint of a coplanar placed pyramid. -/
def openFootprint (Q : OctadicPlacement) : Set (Ambient 2) :=
  {x | ∀ i : Fin 2, |x.ofLp i-(dropLast Q.center).ofLp i| < octadicScale Q.exponent/2}

private theorem planeEmbed_coord (x : Ambient 2) (j : Fin 2) :
    (planeEmbed x).ofLp j.castSucc = x.ofLp j := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 j.castSucc = x.ofLp j
  exact Fin.snoc_castSucc _ _ _

private theorem planeEmbed_height (x : Ambient 2) : (planeEmbed x).ofLp (2 : Fin 3) = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

theorem mem_openFootprint_iff_planeEmbed {Q : OctadicPlacement} (hQ : Coplanar Q) (x : Ambient 2) :
    x ∈ openFootprint Q ↔ planeEmbed x ∈ Q.chart '' horizontalPyramid := by
  let y := Q.chart.symm (planeEmbed x)
  have hY : Q.chart y = planeEmbed x := Q.chart.apply_symm_apply _
  have h0 := coplanar_place_height hQ y
  rw [hY,planeEmbed_height] at h0
  have h0' : y.ofLp 2 = 0 := (mul_eq_zero.mp h0.symm).resolve_left (octadicScale_pos _).ne'
  have hCoord (j : Fin 2) :
      |x.ofLp j-(dropLast Q.center).ofLp j| =
        octadicScale Q.exponent*|y.ofLp j.castSucc| := by
    have h := coplanar_place_coord hQ y j
    rw [hY] at h
    change (planeEmbed x).ofLp j.castSucc = _ at h
    rw [planeEmbed_coord] at h
    rw [h,add_sub_cancel_left,abs_mul,abs_of_pos (octadicScale_pos _)]
    rfl
  have hMem : planeEmbed x ∈ Q.chart '' horizontalPyramid ↔ y ∈ horizontalPyramid := by
    constructor
    · rintro ⟨z,hz,hEq⟩
      rwa [← Q.chart.injective (hEq.trans hY.symm)]
    · exact fun hy => ⟨y,hy,hY⟩
  rw [hMem]
  constructor
  · intro hx j
    have h := hx j
    rw [hCoord,div_eq_mul_inv, mul_lt_mul_iff_right₀ (octadicScale_pos _)] at h
    change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|)
    rw [h0',abs_zero]
    linarith only [h]
  · intro hy j
    have h := hy j
    change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|) at h
    rw [h0',abs_zero] at h
    change |x.ofLp j-(dropLast Q.center).ofLp j| < _
    rw [hCoord,div_eq_mul_inv,mul_lt_mul_iff_right₀ (octadicScale_pos _)]
    linarith only [h]

/-- A nested coplanar window inherits inclusion of the exact plane
footprint. Hence it remains disjoint from every other sibling footprint. -/
theorem openFootprint_mono {A B : OctadicPlacement} (hA : Coplanar A) (hB : Coplanar B)
    (h : A.chart '' horizontalPyramid ⊆ B.chart '' horizontalPyramid) :
    openFootprint A ⊆ openFootprint B := by
  intro x hx
  exact (mem_openFootprint_iff_planeEmbed hB x).mpr (h ((mem_openFootprint_iff_planeEmbed hA x).mp hx))

theorem disjoint_openFootprint {A B : OctadicPlacement} (hA : Coplanar A) (hB : Coplanar B)
    (h : Disjoint (A.chart '' horizontalPyramid) (B.chart '' horizontalPyramid)) :
    Disjoint (openFootprint A) (openFootprint B) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp h
    ((mem_openFootprint_iff_planeEmbed hA x).mp hx) ((mem_openFootprint_iff_planeEmbed hB x).mp hy)

/-- In any coplanar coordinates, disjoint open footprints give the exact
separation of one center from another site's inward collar. -/
theorem disjoint_footprints_collar_dist {A B : OctadicPlacement}
    (h : Disjoint (openFootprint A) (openFootprint B)) {z : Ambient 3} {a : ℝ}
    (hz : ∀ i : Fin 2, |(dropLast z).ofLp i-(dropLast B.center).ofLp i| ≤
      a*octadicScale B.exponent) :
    octadicScale A.exponent/2+(1/2-a)*octadicScale B.exponent ≤ dist z A.center := by
  let u := octadicScale A.exponent
  let v := octadicScale B.exponent
  let C := dropLast A.center
  let D := dropLast B.center
  have hu : 0 < u := octadicScale_pos _
  have hv : 0 < v := octadicScale_pos _
  have huv : 0 < u+v := add_pos hu hv
  have hSep : ∃ j : Fin 2, (u+v)/2 ≤ |C.ofLp j-D.ofLp j| := by
    by_contra! hN
    let x : Ambient 2 := WithLp.toLp 2 (fun j => (v*C.ofLp j+u*D.ofLp j)/(u+v))
    have hC (j : Fin 2) : x.ofLp j-C.ofLp j = (u/(u+v))*(D.ofLp j-C.ofLp j) := by
      change (v*C.ofLp j+u*D.ofLp j)/(u+v)-C.ofLp j = _
      field_simp [huv.ne']
      ring
    have hD (j : Fin 2) : x.ofLp j-D.ofLp j = (v/(u+v))*(C.ofLp j-D.ofLp j) := by
      change (v*C.ofLp j+u*D.ofLp j)/(u+v)-D.ofLp j = _
      field_simp [huv.ne']
      ring
    have hXM : x ∈ openFootprint A := by
      intro j
      change |x.ofLp j-C.ofLp j| < u/2
      rw [hC,abs_mul,abs_of_pos (div_pos hu huv),abs_sub_comm (D.ofLp j) (C.ofLp j)]
      have hMul := mul_lt_mul_of_pos_left (hN j) (div_pos hu huv)
      convert hMul using 1
      field_simp [huv.ne']
    have hXN : x ∈ openFootprint B := by
      intro j
      change |x.ofLp j-D.ofLp j| < v/2
      rw [hD,abs_mul,abs_of_pos (div_pos hv huv)]
      have hMul := mul_lt_mul_of_pos_left (hN j) (div_pos hv huv)
      convert hMul using 1
      field_simp [huv.ne']
    exact Set.disjoint_left.mp h hXM hXN
  obtain ⟨j,hj⟩ := hSep
  have hTri := abs_sub_le (C.ofLp j) ((dropLast z).ofLp j) (D.ofLp j)
  rw [abs_sub_comm (C.ofLp j) ((dropLast z).ofLp j)] at hTri
  have ht := hz j
  have hCoord := PiLp.dist_apply_le z A.center j.castSucc
  have hDist : |(dropLast z).ofLp j-C.ofLp j| ≤ dist z A.center := by
    change |z.ofLp j.castSucc-A.center.ofLp j.castSucc| ≤ _
    simpa only [Real.dist_eq] using hCoord
  change u/2+(1/2-a)*v ≤ _
  change |(dropLast z).ofLp j-D.ofLp j| ≤ a*v at ht
  linarith only [hj,hTri,ht,hDist]

theorem disjoint_footprints_older_collar_misses_ball {A B : OctadicPlacement}
    (h : Disjoint (openFootprint A) (openFootprint B))
    (hWidth : 8*octadicScale A.exponent ≤ octadicScale B.exponent) {z : Ambient 3}
    (hz : ∀ i : Fin 2, |(dropLast z).ofLp i-(dropLast B.center).ofLp i| ≤
      (Certificate.c:ℝ)*octadicScale B.exponent) :
    (12/5:ℝ)*octadicScale A.exponent < dist z A.center := by
  have hc : (19/80:ℝ) < 1/2-(Certificate.c:ℝ) := by
    norm_num [Certificate.c,Certificate.a,Certificate.w]
  have hStrict := mul_lt_mul_of_pos_right hc (octadicScale_pos B.exponent)
  have hNon := mul_le_mul_of_nonneg_left hWidth (show (0:ℝ) ≤ 19/80 by norm_num)
  have hD := disjoint_footprints_collar_dist h hz
  linarith only [hStrict,hNon,hD]

theorem disjoint_footprints_equal_collar_misses_serial_ball {A B : OctadicPlacement}
    (h : Disjoint (openFootprint A) (openFootprint B))
    (hWidth : octadicScale A.exponent ≤ octadicScale B.exponent) {z : Ambient 3}
    (hz : ∀ i : Fin 2, |(dropLast z).ofLp i-(dropLast B.center).ofLp i| ≤
      (Certificate.c:ℝ)*octadicScale B.exponent) :
    (37/50:ℝ)*octadicScale A.exponent < dist z A.center := by
  have hc : (6/25:ℝ) < 1/2-(Certificate.c:ℝ) := by
    norm_num [Certificate.c,Certificate.a,Certificate.w]
  have hStrict := mul_lt_mul_of_pos_right hc (octadicScale_pos B.exponent)
  have hNon := mul_le_mul_of_nonneg_left hWidth (show (0:ℝ) ≤ 6/25 by norm_num)
  have hD := disjoint_footprints_collar_dist h hz
  linarith only [hStrict,hNon,hD]

end ABG4.PhysicalGroupCoplanar
