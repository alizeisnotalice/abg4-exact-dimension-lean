module

public import ABG4.FaceEndpoint
public import ABG4.SteadyRuns
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.LocallyFinite

@[expose] public section
namespace ABG4.PhysicalStage
open Set Filter MeasureTheory Harmonic SixFaces
open scoped Topology

/-- A finite closed planar cellulation, with affine heights that agree
where two cells meet. The exterior flat cells may be unbounded. -/
structure CapProfile where
  cellCount : ℕ
  cell : Fin cellCount → Set (Ambient 2)
  affineHeight : Fin cellCount → Ambient 2 →ᵃ[ℝ] ℝ
  closedCell : ∀ i, IsClosed (cell i)
  covers : ⋃ i, cell i = univ
  agree : ∀ i j x, x ∈ cell i → x ∈ cell j → affineHeight i x = affineHeight j x
  downward : ∀ i x, x ∈ cell i → affineHeight i x ≤ 0

namespace CapProfile

theorem exists_cell (P : CapProfile) (x : Ambient 2) : ∃ i, x ∈ P.cell i :=
  mem_iUnion.mp (P.covers.symm ▸ mem_univ x)

noncomputable def height (P : CapProfile) (x : Ambient 2) : ℝ :=
  P.affineHeight (P.exists_cell x).choose x

theorem height_eq (P : CapProfile) {i : Fin P.cellCount} {x : Ambient 2} (hx : x ∈ P.cell i) :
    P.height x = P.affineHeight i x :=
  P.agree _ _ _ (P.exists_cell x).choose_spec hx

theorem continuous_height (P : CapProfile) : Continuous P.height := by
  apply (locallyFinite_of_finite P.cell).continuous P.covers P.closedCell
  intro i
  exact (P.affineHeight i).continuous_of_finiteDimensional.continuousOn.congr
    (fun x hx => P.height_eq hx)

theorem height_nonpos (P : CapProfile) (x : Ambient 2) : P.height x ≤ 0 := by
  obtain ⟨i, hi⟩ := P.exists_cell x
  rw [P.height_eq hi]
  exact P.downward i x hi

/-- A nodal nonpositivity check suffices on the entire convex cell. -/
theorem affine_nonpos_on_convexHull (f : Ambient 2 →ᵃ[ℝ] ℝ) (vertices : Set (Ambient 2))
    (hnodes : ∀ v ∈ vertices, f v ≤ 0) : ∀ x ∈ convexHull ℝ vertices, f x ≤ 0 := by
  have h : convexHull ℝ vertices ⊆ f ⁻¹' Iic 0 :=
    convexHull_min hnodes ((convex_Iic _).affine_preimage f)
  exact h

/-- Affine interpolants that match at the vertices of a common edge agree
on the entire edge. -/
theorem affine_agree_on_convexHull (f g : Ambient 2 →ᵃ[ℝ] ℝ) (vertices : Set (Ambient 2))
    (hnodes : ∀ v ∈ vertices, f v = g v) : ∀ x ∈ convexHull ℝ vertices, f x = g x := by
  have h : convexHull ℝ vertices ⊆ (f-g) ⁻¹' {0} := by
    apply convexHull_min _ ((convex_singleton (0:ℝ)).affine_preimage (f-g))
    intro x hx
    exact sub_eq_zero.mpr (hnodes x hx)
  intro x hx
  exact sub_eq_zero.mp (h hx)

/-- The flat symbol has a single exterior cell with zero height. -/
noncomputable def flat : CapProfile where
  cellCount := 1
  cell := fun _ => univ
  affineHeight := fun _ => 0
  closedCell := fun _ => isClosed_univ
  covers := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => mem_iUnion.mpr ⟨(0 : Fin 1), mem_univ x⟩⟩
  agree := fun _ _ _ _ _ => rfl
  downward := by simp

theorem flat_height (x : Ambient 2) : flat.height x = 0 := by
  have hx : x ∈ flat.cell (0 : Fin 1) := mem_univ x
  rw [flat.height_eq hx]
  rfl

end CapProfile

theorem isOpen_horizontalPyramid : IsOpen horizontalPyramid := by
  have h : horizontalPyramid = ⋂ j : Fin 2, {x : Ambient 3 |
      |x.ofLp 2| < (1/5)*(1/2-|x.ofLp j.castSucc|)} := by
    ext x
    simp only [horizontalPyramid, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs
      (continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs))

theorem convex_horizontalPyramid : Convex ℝ horizontalPyramid := by
  intro x hx y hy a b ha hb hab j
  change |a*x.ofLp 2+b*y.ofLp 2| < (1/5)*(1/2-|a*x.ofLp j.castSucc+b*y.ofLp j.castSucc|)
  have absBound (i : Fin 3) : |a*x.ofLp i+b*y.ofLp i| ≤ a*|x.ofLp i|+b*|y.ofLp i| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x.ofLp i) (b*y.ofLp i)
  have xbound := hx j
  have ybound := hy j
  rcases ha.eq_or_lt with rfl | hap
  · simp only [zero_add] at hab
    simpa only [hab, zero_mul, zero_add, one_mul] using ybound
  · have hxa := mul_lt_mul_of_pos_left xbound hap
    have hyb := mul_le_mul_of_nonneg_left ybound.le hb
    nlinarith only [absBound 2, absBound j.castSucc, hxa, hyb, hab]

/-- The old fluid inside the unit pyramid before the corresponding site
is installed. -/
def oldFluid : Set (Ambient 3) := horizontalPyramid ∩ upperHalfSpace 2

/-- The actual open fluid in the unit pyramid after graph substitution. -/
def graphCap (P : CapProfile) : Set (Ambient 3) :=
  horizontalPyramid ∩ {x | P.height (dropLast x) < x.ofLp 2}

theorem graphCap_open (P : CapProfile) : IsOpen (graphCap P) :=
  isOpen_horizontalPyramid.inter (isOpen_lt (P.continuous_height.comp (continuous_dropLast 2))
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

theorem oldFluid_subset_graphCap (P : CapProfile) : oldFluid ⊆ graphCap P := by
  rintro x ⟨hx, hz⟩
  exact ⟨hx, (P.height_nonpos _).trans_lt hz⟩

theorem graphCap_flat : graphCap CapProfile.flat = oldFluid := by
  ext x
  change (x ∈ horizontalPyramid ∧ CapProfile.flat.height (dropLast x) < x.ofLp 2) ↔
    (x ∈ horizontalPyramid ∧ 0 < x.ofLp 2)
  rw [CapProfile.flat_height]

private def atHeight (x : Ambient 2) (z : ℝ) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc x.ofLp z)

@[simp] private theorem atHeight_vertical (x : Ambient 2) (z : ℝ) : (atHeight x z).ofLp 2 = z := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp z (Fin.last 2) = z
  exact Fin.snoc_last _ _

@[simp] private theorem atHeight_tangential (x : Ambient 2) (z : ℝ) (j : Fin 2) :
    (atHeight x z).ofLp j.castSucc = x.ofLp j := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp z j.castSucc = x.ofLp j
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem dropLast_atHeight (x : Ambient 2) (z : ℝ) : dropLast (atHeight x z) = x := by
  apply WithLp.ofLp_injective
  funext j
  exact atHeight_tangential x z j

private def dropLastLinear : Ambient 3 →ₗ[ℝ] Ambient 2 where
  toFun := dropLast
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem oldFluid_convex : Convex ℝ oldFluid :=
  convex_horizontalPyramid.inter
    (convex_halfSpace_gt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2).isLinear 0)

theorem oldFluid_nonempty : oldFluid.Nonempty := by
  refine ⟨atHeight 0 (1/20), ?_, ?_⟩
  · intro j
    norm_num
  · change 0 < (atHeight 0 (1/20)).ofLp 2
    norm_num

/-- Each vertical fiber of the cap joins the positive half-pyramid.
Consequently every admissible piecewise affine profile produces a
preconnected actual fluid, including along the interfaces of its cells. -/
theorem graphCap_preconnected (P : CapProfile) : IsPreconnected (graphCap P) := by
  obtain ⟨o, ho⟩ := oldFluid_nonempty
  apply isPreconnected_of_forall o
  intro x hx
  let b (j : Fin 2) := (1/5:ℝ)*(1/2-|x.ofLp j.castSucc|)
  let z := min (b 0) (b 1) / 2
  have hb (j : Fin 2) : 0 < b j := (abs_nonneg _).trans_lt (hx.1 j)
  have hminPos : 0 < min (b 0) (b 1) := lt_min (hb 0) (hb 1)
  have hz : 0 < z := half_pos hminPos
  let peak := atHeight (dropLast x) z
  have hp : peak ∈ oldFluid := by
    constructor
    · intro j
      change |(atHeight (dropLast x) z).ofLp 2| < (1/5)*(1/2-|(atHeight (dropLast x) z).ofLp j.castSucc|)
      rw [atHeight_vertical, atHeight_tangential, abs_of_pos hz]
      change z < b j
      have hmin : min (b 0) (b 1) ≤ b j := by
        fin_cases j
        · exact min_le_left _ _
        · exact min_le_right _ _
      change min (b 0) (b 1) / 2 < b j
      linarith
    · change 0 < (atHeight (dropLast x) z).ofLp 2
      simpa only [atHeight_vertical] using hz
  let fiber := (horizontalPyramid ∩ {y : Ambient 3 | P.height (dropLast x) < y.ofLp 2}) ∩
    (dropLast ⁻¹' {dropLast x})
  have hfv : Convex ℝ fiber :=
    (convex_horizontalPyramid.inter
      (convex_halfSpace_gt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2).isLinear _)).inter
      ((convex_singleton _).linear_preimage dropLastLinear)
  have xmem : x ∈ fiber := ⟨⟨hx.1, hx.2⟩, rfl⟩
  have pmem : peak ∈ fiber := by
    refine ⟨⟨hp.1, ?_⟩, ?_⟩
    · change P.height (dropLast x) < (atHeight (dropLast x) z).ofLp 2
      rw [atHeight_vertical]
      exact (P.height_nonpos _).trans_lt hz
    · exact dropLast_atHeight _ _
  have hsub : fiber ⊆ graphCap P := by
    rintro y ⟨⟨hy, hzy⟩, hyx⟩
    change dropLast y = dropLast x at hyx
    change P.height (dropLast x) < y.ofLp 2 at hzy
    exact ⟨hy, by change P.height (dropLast y) < y.ofLp 2; rwa [hyx]⟩
  exact ⟨oldFluid ∪ fiber, union_subset (oldFluid_subset_graphCap P) hsub, Or.inl ho,
    Or.inr xmem, oldFluid_convex.isPreconnected.union peak hp pmem hfv.isPreconnected⟩

noncomputable def octadicScale (n : ℕ) : ℝ := ((8 : ℝ)^n)⁻¹

theorem octadicScale_pos (n : ℕ) : 0 < octadicScale n := by
  unfold octadicScale
  positivity

theorem octadicScale_add (m n : ℕ) : octadicScale (m+n) = octadicScale m * octadicScale n := by
  simp only [octadicScale, ← inv_pow, ← pow_add]

/-- The actual center, marked coordinate frame and exact eight-adic width
of a site. The marked isometry allows tilted facet normals. -/
structure OctadicPlacement where
  center : Ambient 3
  frame : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3
  exponent : ℕ

namespace OctadicPlacement

noncomputable def unit : OctadicPlacement := ⟨0, LinearIsometryEquiv.refl ℝ (Ambient 3), 0⟩

noncomputable def place (s : OctadicPlacement) (x : Ambient 3) : Ambient 3 :=
  s.center + octadicScale s.exponent • s.frame x

noncomputable def chart (s : OctadicPlacement) : Ambient 3 ≃ₜ Ambient 3 where
  toFun := s.place
  invFun := fun y => s.frame.symm ((octadicScale s.exponent)⁻¹ • (y - s.center))
  left_inv := by
    intro x
    simp only [place, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (octadicScale_pos _).ne', one_smul, LinearIsometryEquiv.symm_apply_apply]
  right_inv := by
    intro y
    simp only [place, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (octadicScale_pos _).ne', one_smul]
    abel
  continuous_toFun := continuous_const.add (s.frame.continuous.fun_const_smul _)
  continuous_invFun := by
    have h : Continuous (fun y : Ambient 3 => y - s.center) := continuous_id.sub continuous_const
    exact s.frame.symm.continuous.comp (h.fun_const_smul _)

@[simp] theorem unit_chart_apply (x : Ambient 3) : unit.chart x = x := by
  change unit.place x = x
  simp [unit, place, octadicScale]

theorem dist_place (s : OctadicPlacement) (x y : Ambient 3) :
    dist (s.place x) (s.place y) = octadicScale s.exponent * dist x y := by
  simp only [place, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (octadicScale_pos _)]
  rw [← map_sub, s.frame.norm_map]

/-- Local child coordinates are composed before the parent placement.
The new exact scale exponent is the sum of the two exponents. -/
noncomputable def child (parent localSite : OctadicPlacement) : OctadicPlacement where
  center := parent.place localSite.center
  frame := localSite.frame.trans parent.frame
  exponent := parent.exponent + localSite.exponent

theorem child_place (parent localSite : OctadicPlacement) (x : Ambient 3) :
    (parent.child localSite).place x = parent.place (localSite.place x) := by
  simp only [child, place, octadicScale_add, LinearIsometryEquiv.trans_apply, map_add, map_smul, smul_add, smul_smul]
  exact add_assoc _ _ _

theorem child_chart_image (parent localSite : OctadicPlacement) (W : Set (Ambient 3)) :
    (parent.child localSite).chart '' W = parent.chart '' (localSite.chart '' W) := by
  rw [image_image]
  congr 1
  funext x
  exact child_place parent localSite x

end OctadicPlacement

/-- In a fully contained single-facet chart, the affine height test becomes
the child's upward-coordinate test. `normal` specifies the sign and scale
of the marked normal; `projected` is the projected Whitney containment. -/
theorem graphCap_inter_chart_of_affineFacet (P : CapProfile) (s : OctadicPlacement)
    (i : Fin P.cellCount) (nested : s.chart '' horizontalPyramid ⊆ horizontalPyramid)
    (projected : ∀ x ∈ horizontalPyramid, dropLast (s.place x) ∈ P.cell i)
    (center : P.affineHeight i (dropLast s.center) = s.center.ofLp 2)
    {ν : ℝ} (hν : 0 < ν) (normal : ∀ x : Ambient 3,
      (s.frame x).ofLp 2 - (P.affineHeight i).linear (dropLast (s.frame x)) = ν*x.ofLp 2) :
    graphCap P ∩ (s.chart '' horizontalPyramid) = s.chart '' oldFluid := by
  let t := octadicScale s.exponent
  have ht : 0 < t := octadicScale_pos _
  have heightTest (x : Ambient 3) (hx : x ∈ horizontalPyramid) :
      P.height (dropLast (s.place x)) < (s.place x).ofLp 2 ↔ 0 < x.ofLp 2 := by
    rw [P.height_eq (projected x hx), ← sub_pos]
    have hp : dropLast (s.place x) = dropLast s.center + t • dropLast (s.frame x) := by
      change dropLastLinear (s.center + t • s.frame x) =
        dropLastLinear s.center + t • dropLastLinear (s.frame x)
      rw [map_add, map_smul]
    have ha := (P.affineHeight i).map_vadd (dropLast s.center) (t • dropLast (s.frame x))
    change P.affineHeight i (t • dropLast (s.frame x) + dropLast s.center) =
      (P.affineHeight i).linear (t • dropLast (s.frame x)) + P.affineHeight i (dropLast s.center) at ha
    rw [map_smul, smul_eq_mul, center] at ha
    rw [hp, add_comm (dropLast s.center), ha]
    change 0 < s.center.ofLp 2 + t*(s.frame x).ofLp 2 -
      (t*(P.affineHeight i).linear (dropLast (s.frame x)) + s.center.ofLp 2) ↔ 0 < x.ofLp 2
    rw [show s.center.ofLp 2 + t*(s.frame x).ofLp 2 -
      (t*(P.affineHeight i).linear (dropLast (s.frame x)) + s.center.ofLp 2) =
        t*((s.frame x).ofLp 2 - (P.affineHeight i).linear (dropLast (s.frame x))) by ring,
      normal, mul_pos_iff_of_pos_left ht, mul_pos_iff_of_pos_left hν]
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨hx, (heightTest x hx).1 hy.2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
    have hw : s.chart x ∈ s.chart '' horizontalPyramid := ⟨x, hx, rfl⟩
    exact ⟨⟨nested hw, (heightTest x hx).2 hz⟩, hw⟩

structure Site where
  placement : OctadicPlacement
  generation : ℕ

noncomputable def profileAt (p : ℝ) (positive : CapProfile) (n : ℕ) : CapProfile := by
  classical
  exact if highLabel p n then positive else CapProfile.flat

/-- The label used by the actual cap installation is the label counted by
the calibrated prefix count, including at the end of a square epoch. -/
theorem highLabel_iff_prefix_increment {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    highLabel p n ↔ prefixCount p (n+1) = prefixCount p n+1 := by
  let j := n.sqrt
  have hlo : j^2 ≤ n := Nat.sqrt_le' n
  have hhi : n < (j+1)^2 := Nat.lt_succ_sqrt' n
  have square : (j+1)^2 = j^2+(2*j+1) := by ring
  have hnxt : prefixCount p (n+1) = inEpoch p j (n-j^2+1) := by
    by_cases hn : n+1 < (j+1)^2
    · have js : (n+1).sqrt = j := (Nat.eq_sqrt'.2 ⟨by omega, hn⟩).symm
      rw [prefixCount, js, show n+1-j^2 = n-j^2+1 by omega]
    · have he : n+1 = (j+1)^2 := by omega
      have s : ((j+1)^2).sqrt = j+1 := (Nat.eq_sqrt'.2 ⟨le_rfl, by
        have h : (j+1+1)^2 = (j+1)^2+(2*(j+1)+1) := by ring
        omega⟩).symm
      rw [he, prefixCount, s, Nat.sub_self, (epoch_join hp hp' (j+1)).1,
        show n-j^2+1 = 2*j+1 by omega, (epoch_join hp hp' j).2]
  have htest : quota p j+(n-j^2) < quota p (j+1) ↔ highLabel p n := by
    have hq := (quota_steps hp hp' j).1
    change _ ↔ n < j^2+(quota p (j+1)-quota p j)
    omega
  have hmono : inEpoch p j (n-j^2) ≤ inEpoch p j (n-j^2+1) := by
    exact min_le_min (Nat.add_le_add_left (Nat.le_succ _) _) le_rfl
  have hbit := epoch_bit p j (n-j^2)
  change highLabel p n ↔ prefixCount p (n+1) = inEpoch p j (n-j^2)+1
  rw [hnxt]
  by_cases hh : highLabel p n
  · rw [ite_eq_left (htest.mpr hh)] at hbit
    simp only [hh, true_iff]
    omega
  · rw [ite_eq_right (fun h => hh (htest.mp h))] at hbit
    simp only [hh, false_iff]
    omega

noncomputable def siteWindow (s : Site) : Set (Ambient 3) := s.placement.chart '' horizontalPyramid

noncomputable def siteOldFluid (s : Site) : Set (Ambient 3) := s.placement.chart '' oldFluid

noncomputable def siteCap (p : ℝ) (positive : CapProfile) (s : Site) : Set (Ambient 3) :=
  s.placement.chart '' graphCap (profileAt p positive s.generation)

theorem siteCap_open (p : ℝ) (positive : CapProfile) (s : Site) : IsOpen (siteCap p positive s) :=
  s.placement.chart.isOpenMap _ (graphCap_open _)

theorem siteCap_preconnected (p : ℝ) (positive : CapProfile) (s : Site) :
    IsPreconnected (siteCap p positive s) :=
  (graphCap_preconnected _).image _ s.placement.chart.continuous.continuousOn

theorem siteOldFluid_nonempty (s : Site) : (siteOldFluid s).Nonempty := oldFluid_nonempty.image _

theorem siteOldFluid_subset_cap (p : ℝ) (positive : CapProfile) (s : Site) :
    siteOldFluid s ⊆ siteCap p positive s := image_mono (oldFluid_subset_graphCap _)

theorem siteCap_subset_window (p : ℝ) (positive : CapProfile) (s : Site) :
    siteCap p positive s ⊆ siteWindow s := image_mono inter_subset_left

theorem siteCap_eq_oldFluid_of_low (p : ℝ) (positive : CapProfile) (s : Site)
    (h : ¬ highLabel p s.generation) : siteCap p positive s = siteOldFluid s := by
  classical
  simp only [siteCap, siteOldFluid, profileAt, ite_eq_right h, graphCap_flat]

theorem siteCap_inter_child_of_affineFacet (p : ℝ) (positive : CapProfile) (parent : Site)
    (localSite : OctadicPlacement) (j : ℕ)
    (i : Fin (profileAt p positive parent.generation).cellCount)
    (nested : localSite.chart '' horizontalPyramid ⊆ horizontalPyramid)
    (projected : ∀ x ∈ horizontalPyramid,
      dropLast (localSite.place x) ∈ (profileAt p positive parent.generation).cell i)
    (center : (profileAt p positive parent.generation).affineHeight i (dropLast localSite.center) =
      localSite.center.ofLp 2)
    {ν : ℝ} (hν : 0 < ν) (normal : ∀ x : Ambient 3,
      (localSite.frame x).ofLp 2 - ((profileAt p positive parent.generation).affineHeight i).linear
        (dropLast (localSite.frame x)) = ν*x.ofLp 2) :
    let child : Site := ⟨parent.placement.child localSite, j⟩
    siteCap p positive parent ∩ siteWindow child = siteOldFluid child := by
  change (parent.placement.chart '' graphCap (profileAt p positive parent.generation)) ∩
    ((parent.placement.child localSite).chart '' horizontalPyramid) =
      (parent.placement.child localSite).chart '' oldFluid
  rw [OctadicPlacement.child_chart_image, OctadicPlacement.child_chart_image,
    ← image_inter parent.placement.chart.injective,
    graphCap_inter_chart_of_affineFacet _ _ i nested projected center hν normal]

/-- The graft after installing the first `n` sites in their physical
order. The stage contains exactly the union of their open graph caps. -/
noncomputable def graftStage (p : ℝ) (positive : CapProfile) (sites : ℕ → Site) : ℕ → Set (Ambient 3)
  | 0 => ∅
  | n+1 => graftStage p positive sites n ∪ siteCap p positive (sites n)

noncomputable def fluidStage (p : ℝ) (positive : CapProfile) (sites : ℕ → Site) (n : ℕ) :
    Set (Ambient 3) := horizontalRoot (graftStage p positive sites n)

noncomputable def graft (p : ℝ) (positive : CapProfile) (sites : ℕ → Site) : Set (Ambient 3) :=
  ⋃ n, graftStage p positive sites n

section Stages

variable (p : ℝ) (positive : CapProfile) (sites : ℕ → Site)

theorem fluidStage_zero : fluidStage p positive sites 0 = upperHalfSpace 2 := by
  simp only [fluidStage, horizontalRoot, graftStage, union_empty]

theorem fluidStage_succ (n : ℕ) :
    fluidStage p positive sites (n+1) = fluidStage p positive sites n ∪ siteCap p positive (sites n) := by
  simp only [fluidStage, horizontalRoot, graftStage, union_assoc]

theorem graftStage_monotone : Monotone (graftStage p positive sites) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem fluidStage_monotone : Monotone (fluidStage p positive sites) :=
  monotone_nat_of_le_succ fun n => by rw [fluidStage_succ]; exact subset_union_left

theorem graftStage_open (n : ℕ) : IsOpen (graftStage p positive sites n) := by
  induction n with
  | zero => exact isOpen_empty
  | succ n ih => exact ih.union (siteCap_open p positive (sites n))

private theorem upperHalfSpace_open : IsOpen (upperHalfSpace 2) :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

theorem fluidStage_open (n : ℕ) : IsOpen (fluidStage p positive sites n) :=
  upperHalfSpace_open.union (graftStage_open p positive sites n)

theorem graft_open : IsOpen (graft p positive sites) := isOpen_iUnion (graftStage_open p positive sites)

theorem fluidStage_union : (⋃ n, fluidStage p positive sites n) = horizontalRoot (graft p positive sites) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn | hn⟩ := mem_iUnion.mp hx
    · exact Or.inl hn
    · exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, Or.inr hn⟩

theorem graftStage_subset_horizontalPyramid
    (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid) (n : ℕ) :
    graftStage p positive sites n ⊆ horizontalPyramid := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih => exact union_subset ih ((siteCap_subset_window p positive (sites n)).trans (inside n))

theorem graft_subset_horizontalPyramid (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid) :
    graft p positive sites ⊆ horizontalPyramid :=
  iUnion_subset (graftStage_subset_horizontalPyramid p positive sites inside)

/-- Installation preserves the existing fluid outside the site window and
installs the exact epigraph of the chosen profile inside the window. -/
theorem fluidStage_succ_inter_window (n : ℕ)
    (old : fluidStage p positive sites n ∩ siteWindow (sites n) = siteOldFluid (sites n)) :
    fluidStage p positive sites (n+1) ∩ siteWindow (sites n) = siteCap p positive (sites n) := by
  rw [fluidStage_succ, union_inter_distrib_right, old,
    inter_eq_left.mpr (siteCap_subset_window p positive (sites n)),
    union_eq_right.mpr (siteOldFluid_subset_cap p positive (sites n))]

theorem fluidStage_succ_diff_window (n : ℕ) :
    fluidStage p positive sites (n+1) \ siteWindow (sites n) =
      fluidStage p positive sites n \ siteWindow (sites n) := by
  rw [fluidStage_succ, union_sdiff_distrib, sdiff_eq_empty.mpr (siteCap_subset_window p positive (sites n)), union_empty]

private theorem rootPoint_mem_upper : facetShift ∈ upperHalfSpace 2 := by
  change (0:ℝ) < if (2:Fin 3) = 2 then 1/2 else 0
  norm_num

theorem fluidStage_preconnected
    (old : ∀ n, fluidStage p positive sites n ∩ siteWindow (sites n) = siteOldFluid (sites n)) (n : ℕ) :
    IsPreconnected (fluidStage p positive sites n) := by
  induction n with
  | zero =>
    rw [fluidStage_zero]
    exact (convex_halfSpace_gt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2).isLinear 0).isPreconnected
  | succ n ih =>
    rw [fluidStage_succ]
    obtain ⟨x, hx⟩ := siteOldFluid_nonempty (sites n)
    have hx' : x ∈ fluidStage p positive sites n ∩ siteWindow (sites n) := (old n).symm ▸ hx
    exact ih.union x hx'.1 (siteOldFluid_subset_cap p positive (sites n) hx)
      (siteCap_preconnected p positive (sites n))

theorem horizontalRoot_graft_preconnected
    (old : ∀ n, fluidStage p positive sites n ∩ siteWindow (sites n) = siteOldFluid (sites n)) :
    IsPreconnected (horizontalRoot (graft p positive sites)) := by
  rw [← fluidStage_union]
  exact isPreconnected_iUnion ⟨facetShift, mem_iInter.mpr fun n => Or.inl rootPoint_mem_upper⟩
    (fluidStage_preconnected p positive sites old)

/-- Almost-sure convergence of actual Brownian exit observations of the
physical stages, from the same plane sample and the same Wiener path. -/
theorem physical_stage_exit_convergence (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid) :
    ∀ᵐ w ∂rootExperiment, Tendsto (fun n => rootObservation (fluidStage p positive sites n) w)
      atTop (𝓝 (rootObservation (horizontalRoot (graft p positive sites)) w)) := by
  have hbound : ∀ x ∈ ⋃ n, fluidStage p positive sites n, -(1/10:ℝ) ≤ x.ofLp 2 := by
    rw [fluidStage_union]
    exact horizontalRoot_bounded_below (graft_subset_horizontalPyramid p positive sites inside)
  simpa only [fluidStage_union] using rootExperiment_stage_convergence _ (fluidStage_open p positive sites)
    (fluidStage_monotone p positive sites) hbound

end Stages

/-- Local chart data and physical installation order of the marked tree.
The root has the unit chart, each remaining site has an earlier parent,
and its local placement records the chart in the parent coordinates. -/
structure PlacedTree where
  parent : ℕ → ℕ
  earlier : ∀ n, 0 < n → parent n < n
  localPlacement : ℕ → OctadicPlacement
  properScale : ∀ n, 0 < n → 0 < (localPlacement n).exponent

namespace PlacedTree

noncomputable def site (T : PlacedTree) (n : ℕ) : Site :=
  if h : n = 0 then ⟨OctadicPlacement.unit, 0⟩ else
    let previous := T.site (T.parent n)
    ⟨previous.placement.child (T.localPlacement n), previous.generation+1⟩
termination_by n
decreasing_by exact T.earlier _ (Nat.pos_of_ne_zero h)

@[simp] theorem site_zero (T : PlacedTree) : T.site 0 = ⟨OctadicPlacement.unit, 0⟩ := by
  rw [site]
  rfl

theorem site_step (T : PlacedTree) {n : ℕ} (hn : 0 < n) : T.site n =
    ⟨(T.site (T.parent n)).placement.child (T.localPlacement n), (T.site (T.parent n)).generation+1⟩ := by
  rw [site, dite_eq_right hn.ne']

theorem exponent_increases (T : PlacedTree) {n : ℕ} (hn : 0 < n) :
    (T.site (T.parent n)).placement.exponent < (T.site n).placement.exponent := by
  conv_rhs => rw [T.site_step hn]
  exact Nat.lt_add_of_pos_right (T.properScale n hn)

@[simp] theorem root_window (T : PlacedTree) : siteWindow (T.site 0) = horizontalPyramid := by
  simp [siteWindow]

@[simp] theorem root_oldFluid (T : PlacedTree) : siteOldFluid (T.site 0) = oldFluid := by
  simp [siteOldFluid]

end PlacedTree

/-- Local tests for a child pyramid placed over a single parent facet. -/
structure LocalFacetGeometry (P : CapProfile) (s : OctadicPlacement) where
  cell : Fin P.cellCount
  nested : s.chart '' horizontalPyramid ⊆ horizontalPyramid
  projected : ∀ x ∈ horizontalPyramid, dropLast (s.place x) ∈ P.cell cell
  center : P.affineHeight cell (dropLast s.center) = s.center.ofLp 2
  normalScale : ℝ
  normalScale_pos : 0 < normalScale
  normal : ∀ x : Ambient 3, (s.frame x).ofLp 2 - (P.affineHeight cell).linear
    (dropLast (s.frame x)) = normalScale*x.ofLp 2

/-- The local parent-facet checks for a proposed installation order. The
flat-fluid identity is tested against the one actual parent epigraph,
and any intervening site has a window disjoint from the child window. -/
structure FacetIncidence (p : ℝ) (positive : CapProfile) (T : PlacedTree) : Prop where
  insideParent : ∀ n, 0 < n → siteWindow (T.site n) ⊆ siteWindow (T.site (T.parent n))
  flatInsideParent : ∀ n, 0 < n →
    siteCap p positive (T.site (T.parent n)) ∩ siteWindow (T.site n) = siteOldFluid (T.site n)
  interveningDisjoint : ∀ n j, T.parent n < j → j < n → Disjoint (siteWindow (T.site j)) (siteWindow (T.site n))

namespace FacetIncidence

variable {p : ℝ} {positive : CapProfile} {T : PlacedTree}

theorem of_local_geometry
    (geom : ∀ n, 0 < n → LocalFacetGeometry (profileAt p positive (T.site (T.parent n)).generation)
      (T.localPlacement n))
    (disjoint : ∀ n j, T.parent n < j → j < n → Disjoint (siteWindow (T.site j)) (siteWindow (T.site n))) :
    FacetIncidence p positive T where
  insideParent := by
    intro n hn
    rw [T.site_step hn]
    change ((T.site (T.parent n)).placement.child (T.localPlacement n)).chart '' horizontalPyramid ⊆ _
    rw [OctadicPlacement.child_chart_image]
    exact image_mono (geom n hn).nested
  flatInsideParent := by
    intro n hn
    rw [T.site_step hn]
    exact siteCap_inter_child_of_affineFacet p positive (T.site (T.parent n)) (T.localPlacement n)
      ((T.site (T.parent n)).generation + 1) (geom n hn).cell (geom n hn).nested
      (geom n hn).projected (geom n hn).center (geom n hn).normalScale_pos (geom n hn).normal
  interveningDisjoint := disjoint

theorem inside_root (F : FacetIncidence p positive T) (n : ℕ) :
    siteWindow (T.site n) ⊆ horizontalPyramid := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [T.root_window]
    · exact (F.insideParent n hn).trans (ih _ (T.earlier _ hn))

private theorem fluidStage_inter_eq_of_disjoint {p : ℝ} {positive : CapProfile} (sites : ℕ → Site)
    {W : Set (Ambient 3)} {m n : ℕ} (h : m ≤ n)
    (hd : ∀ j, m ≤ j → j < n → Disjoint (siteWindow (sites j)) W) :
    fluidStage p positive sites n ∩ W = fluidStage p positive sites m ∩ W := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    rcases h.eq_or_lt with rfl | hn
    · rfl
    have hm : m ≤ n := Nat.le_of_lt_succ hn
    have had : Disjoint (siteCap p positive (sites n)) W :=
      (hd n hm n.lt_succ_self).mono_left (siteCap_subset_window _ _ _)
    rw [fluidStage_succ, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp had, union_empty]
    exact ih hm (fun j hj hlt => hd j hj (hlt.trans n.lt_succ_self))

/-- The old-fluid identity at the physical stage follows from immediate
parent geometry and the installation order. -/
theorem actual_stage_flat (F : FacetIncidence p positive T) (n : ℕ) :
    fluidStage p positive T.site n ∩ siteWindow (T.site n) = siteOldFluid (T.site n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [fluidStage_zero, T.root_window, T.root_oldFluid, oldFluid, inter_comm]
    let m := T.parent n
    have hm : m < n := T.earlier n hn
    have hsub := F.insideParent n hn
    calc
      _ = fluidStage p positive T.site (m+1) ∩ siteWindow (T.site n) := by
        apply fluidStage_inter_eq_of_disjoint _ hm
        exact fun j hj hlt => F.interveningDisjoint n j hj hlt
      _ = (fluidStage p positive T.site (m+1) ∩ siteWindow (T.site m)) ∩ siteWindow (T.site n) := by
        rw [inter_assoc, inter_eq_right.mpr hsub]
      _ = _ := by rw [fluidStage_succ_inter_window p positive T.site m (ih m hm), F.flatInsideParent n hn]

private theorem cap_subset_graftStage {j n : ℕ} (hj : j < n) :
    siteCap p positive (T.site j) ⊆ graftStage p positive T.site n := by
  have h : siteCap p positive (T.site j) ⊆ graftStage p positive T.site (j+1) := subset_union_right
  exact h.trans (graftStage_monotone p positive T.site hj)

theorem graftStage_preconnected (F : FacetIncidence p positive T) (n : ℕ) :
    IsPreconnected (graftStage p positive T.site n) := by
  induction n with
  | zero => exact isPreconnected_empty
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [graftStage, empty_union] using siteCap_preconnected p positive (T.site 0)
    · obtain ⟨x, hx⟩ := siteOldFluid_nonempty (T.site n)
      have hx' : x ∈ siteCap p positive (T.site (T.parent n)) ∩ siteWindow (T.site n) :=
        (F.flatInsideParent n hn).symm ▸ hx
      exact ih.union x (cap_subset_graftStage (T.earlier n hn) hx'.1)
        (siteOldFluid_subset_cap p positive (T.site n) hx) (siteCap_preconnected _ _ _)

theorem graft_preconnected (F : FacetIncidence p positive T) : IsPreconnected (graft p positive T.site) := by
  obtain ⟨x, hx⟩ := siteOldFluid_nonempty (T.site 0)
  apply isPreconnected_of_forall x
  intro y hy
  obtain ⟨n, hny⟩ := mem_iUnion.mp hy
  exact ⟨graftStage p positive T.site (n+1), subset_iUnion _ _,
    cap_subset_graftStage (Nat.zero_lt_succ n) (siteOldFluid_subset_cap p positive _ hx),
    graftStage_monotone p positive T.site (Nat.le_succ n) hny,
    F.graftStage_preconnected _⟩

/-- The explicit mixed graph installation determines an open preconnected
graft inside the unit horizontal pyramid. Its fluid with the resident
half-space is an outward exhaustion by open preconnected stages. -/
theorem physical_graft_topology (F : FacetIncidence p positive T) :
    let G := graft p positive T.site
    G ⊆ horizontalPyramid ∧ IsOpen G ∧ IsPreconnected G ∧
    IsOpen (horizontalRoot G) ∧ IsPreconnected (horizontalRoot G) := by
  exact ⟨graft_subset_horizontalPyramid p positive T.site F.inside_root,
    graft_open p positive T.site, F.graft_preconnected,
    upperHalfSpace_open.union (graft_open p positive T.site),
    horizontalRoot_graft_preconnected p positive T.site F.actual_stage_flat⟩

theorem physical_exit_finite (F : FacetIncidence p positive T) (pole : Ambient 3) :
    ∀ᵐ γ ∂euclideanWiener 3 pole, exitTime (horizontalRoot (graft p positive T.site)) γ ≠ ⊤ :=
  euclideanWiener_ae_finiteExit_of_lower_coordinate_bound pole 2
    (horizontalRoot_bounded_below F.physical_graft_topology.1)

/-- The explicit mixed stage union is the domain input to the six-face
theorem. The remaining probability input concerns the actual root law
of that union. -/
theorem center_box_endpoint_of_physical_cylinders (F : FacetIncidence p positive T)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (hp : p = density endpoint (2*χ₀) χ₀ h₁ χ₁)
    (trace : ∀ᵐ z ∂horizontalRootMeasure (graft p positive T.site),
      CylinderEstimates (horizontalRootMeasure (graft p positive T.site)) z p (2*χ₀) h₁ χ₀ χ₁) :
    let D := cube ∪ (⋃ f, faceChart f ⁻¹' graft p positive T.site)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint := by
  obtain ⟨hG, _, _, hU, hconn⟩ := F.physical_graft_topology
  apply center_box_endpoint_of_root_cylinders _ hG hU hconn c₀ c₁ surplus
  rwa [← hp]

end FacetIncidence

/-- Exact upward rounding to the height grid of spacing `α`. -/
noncomputable def roundedHeight (α z : ℝ) : ℝ := α * (⌈z/α⌉ : ℤ)

theorem roundedHeight_bounds {α z : ℝ} (hα : 0 < α) (hz : z ≤ 0) :
    z ≤ roundedHeight α z ∧ roundedHeight α z < z+α ∧ roundedHeight α z ≤ 0 := by
  have roundMin := mul_le_mul_of_nonneg_left (Int.le_ceil (z/α)) hα.le
  have roundMax := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (z/α)) hα
  have cancelScale : α*(z/α) = z := by rw [mul_comm, div_mul_cancel₀ _ hα.ne']
  have hceil : (⌈z/α⌉ : ℤ) ≤ 0 := by simpa using Int.ceil_mono (div_nonpos_of_nonpos_of_nonneg hz hα.le)
  refine ⟨?_, ?_, mul_nonpos_of_nonneg_of_nonpos hα.le (by exact_mod_cast hceil)⟩
  · rwa [cancelScale] at roundMin
  · simpa only [roundedHeight, mul_add, cancelScale, mul_one] using roundMax

theorem roundedHeight_zero (α : ℝ) : roundedHeight α 0 = 0 := by simp [roundedHeight]

/-- The R42 half-width is an exact integer multiple of the right-triangle
mesh side. The equalities use the published rational parameters. -/
theorem r42_mesh_nodes : Certificate.c / Certificate.tau = (2:ℚ)^157 + (2:ℚ)^115 ∧
    Certificate.eps * Certificate.delta^2/4 = 1/(2:ℚ)^218 := by
  decide +kernel

def r42MeshHalfCount : ℕ := 2^157 + 2^115

def r42MeshAxis (j : ℕ) : ℚ := -Certificate.c + j*Certificate.tau

theorem r42_meshAxis_endpoints : r42MeshAxis 0 = -Certificate.c ∧
    r42MeshAxis r42MeshHalfCount = 0 ∧ r42MeshAxis (2*r42MeshHalfCount) = Certificate.c := by
  decide +kernel

theorem r42_meshAxis_step (j : ℕ) : r42MeshAxis (j+1) - r42MeshAxis j = Certificate.tau := by
  simp only [r42MeshAxis, Nat.cast_add, Nat.cast_one]
  ring

/-- The exact rational square grid, including the outer row and column of
vertices. The Lean definition indexes the nodes without enumerating them. -/
noncomputable def r42MeshNode (j : Fin 2 → Fin (2*r42MeshHalfCount+1)) : Ambient 2 :=
  WithLp.toLp 2 (fun i => (r42MeshAxis (j i) : ℝ))

theorem r42_meshNode_inside (j : Fin 2 → Fin (2*r42MeshHalfCount+1)) (i : Fin 2) :
    -(Certificate.c:ℝ) ≤ (r42MeshNode j).ofLp i ∧ (r42MeshNode j).ofLp i ≤ (Certificate.c:ℝ) := by
  have ht : 0 ≤ Certificate.tau := by decide +kernel
  have mon : Monotone r42MeshAxis := by
    intro a b hab
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) ht)
  have hlo := mon (Nat.zero_le (j i).val)
  have hhi := mon (Nat.le_of_lt_succ (j i).isLt)
  rw [r42_meshAxis_endpoints.1] at hlo
  rw [r42_meshAxis_endpoints.2.2] at hhi
  change -(Certificate.c:ℝ) ≤ (r42MeshAxis (j i):ℝ) ∧ (r42MeshAxis (j i):ℝ) ≤ (Certificate.c:ℝ)
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

noncomputable def r42RationalHeight (z : ℝ) : ℚ :=
  (⌈z/(1/(2:ℝ)^218)⌉ : ℤ) / (2:ℚ)^218

theorem r42_rationalHeight_cast (z : ℝ) : (r42RationalHeight z : ℝ) = roundedHeight (1/(2:ℝ)^218) z := by
  simp [r42RationalHeight, roundedHeight, div_eq_mul_inv, mul_comm]

/-- With the exact R42 height quantum, upward rounding preserves the
depth bound and keeps every node with the retained height margin negative. -/
theorem r42_node_rounding (z : ℝ) (hdepth : -2*(Certificate.eps:ℝ) ≤ z) (hz : z ≤ 0) :
    let α : ℝ := 1/(2:ℝ)^218
    let r := roundedHeight α z;
    (-2*(Certificate.eps:ℝ)) ≤ r ∧ r ≤ 0 ∧ 0 ≤ r-z ∧
    r-z < (Certificate.eps:ℝ)*(Certificate.delta:ℝ)^2 ∧
    (z ≤ -(149/250:ℝ)*(Certificate.eps:ℝ) → r < 0) := by
  let α : ℝ := 1/(2:ℝ)^218
  have hα : 0 < α := by positivity
  obtain ⟨hl, hu, hn⟩ := roundedHeight_bounds hα hz
  have quantum : α < (Certificate.eps:ℝ)*(Certificate.delta:ℝ)^2 := by
    norm_num [α, Certificate.eps, Certificate.delta]
  have margin : α < (149/250:ℝ)*(Certificate.eps:ℝ) := by norm_num [α, Certificate.eps]
  refine ⟨hdepth.trans hl, hn, sub_nonneg.mpr hl, ?_, fun hm => ?_⟩
  · change roundedHeight α z - z < _
    linarith only [hu, quantum]
  · change roundedHeight α z < 0
    apply hu.trans
    calc
      z+α ≤ -(149/250:ℝ)*(Certificate.eps:ℝ)+α := add_le_add hm le_rfl
      _ = α-(149/250:ℝ)*(Certificate.eps:ℝ) := by ring
      _ < 0 := sub_neg.mpr margin

end ABG4.PhysicalStage
