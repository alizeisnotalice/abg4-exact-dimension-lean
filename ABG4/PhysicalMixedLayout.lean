module

public import ABG4.OrganizedSites
public import ABG4.OrientedFacetWindows

@[expose] public section
namespace ABG4.PhysicalMixedLayout
open Set Filter MeasureTheory Harmonic OrganizedSites PhysicalStage OctadicWhitney RoundedGenerator SixFaces
open scoped Topology

/-- The low symbol uses the single unit square, with the grid starting
at its lexicographically first vertex and the identity oriented frame. -/
noncomputable def flatVertex : Ambient 2 := point (-1/2) (-1/2)

def unitSquare : Square := ⟨0, fun _ => 0⟩

noncomputable def flatInterior : Set (Ambient 2) := openSquare flatVertex unitSquare

theorem flatInterior_iff (x : Ambient 2) :
    x ∈ flatInterior ↔ ∀ i : Fin 2, x.ofLp i ∈ Ioo (-(1/2:ℝ)) (1/2) := by
  have h (i : Fin 2) : flatVertex.ofLp i = (-1:ℝ)/2 := by
    change (if i = 0 then (-1:ℝ)/2 else (-1:ℝ)/2) = _
    simp
  have hlo (i : Fin 2) : lower flatVertex unitSquare i = -(1/2:ℝ) := by
    norm_num [lower,unitSquare,h]
  have hup (i : Fin 2) : upper flatVertex unitSquare i = (1/2:ℝ) := by
    norm_num [upper,unitSquare,octadicScale,h]
  simp only [flatInterior,openSquare,mem_ofPred_eq,hlo,hup]

theorem flatInterior_open : IsOpen flatInterior := openSquare_isOpen _ _

theorem flatInterior_bounded : Bornology.IsBounded flatInterior := by
  apply (Metric.isBounded_closedBall (x := lowerCorner flatVertex unitSquare) (r := Real.sqrt 2)).subset
  intro x hx
  apply Metric.mem_closedBall.mpr
  simpa [unitSquare,octadicScale] using
    (dist_le_diameter (openSquare_subset_closedSquare _ _ hx) (lowerCorner_mem flatVertex unitSquare))

def flatCatalog : Set Square := {q | Maximal flatVertex flatInterior q}

theorem flatCatalog_nonempty : flatCatalog.Nonempty := by
  have h0 : (0 : Ambient 2) ∈ flatInterior := (flatInterior_iff 0).mpr (by intro i; norm_num)
  obtain ⟨q,hq,_⟩ := maximal_closed_cover flatVertex flatInterior_open h0
  exact ⟨q,hq⟩

theorem flatCatalog_finite_level (k : ℕ) : {q : Square | q.level = k ∧ q ∈ flatCatalog}.Finite :=
  finite_maximal_level flatVertex flatInterior_bounded k

theorem flatCatalog_cover {x : Ambient 2} (hx : x ∈ flatInterior) (hg : x ∉ gridLines flatVertex) :
    ∃ q ∈ flatCatalog, x ∈ openSquare flatVertex q :=
  maximal_open_cover flatVertex flatInterior_open hx hg

private theorem flat_center_margin {q : Square} (hq : q ∈ flatCatalog) (j : Fin 2) :
    |(squareCenter flatVertex q).ofLp j|+octadicScale q.level/2 ≤ 1/2 := by
  let p : Ambient 2 := WithLp.toLp 2 (fun i => upper flatVertex q i)
  have hp : p ∈ closedSquare flatVertex q := by
    intro i
    change lower flatVertex q i ≤ upper flatVertex q i ∧ upper flatVertex q i ≤ upper flatVertex q i
    rw [upper_eq_lower_add_width]
    exact ⟨le_add_of_nonneg_right (octadicScale_pos _).le,le_rfl⟩
  have ha : Maximal flatVertex flatInterior q := hq
  have hl := ((flatInterior_iff _).mp (ha.1.subset (lowerCorner_mem flatVertex q)) j).1
  have hu := ((flatInterior_iff _).mp (ha.1.subset hp) j).2
  change -(1/2:ℝ) < lower flatVertex q j at hl
  change upper flatVertex q j < (1/2:ℝ) at hu
  rw [upper_eq_lower_add_width] at hu
  change |lower flatVertex q j+octadicScale q.level/2|+octadicScale q.level/2 ≤ 1/2
  apply le_sub_iff_add_le.mp
  apply abs_le.mpr
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

noncomputable def flatWindow (q : Square) : Set (Ambient 3) :=
  (intrinsicPlacement flatVertex q).chart '' horizontalPyramid

/-- The lateral square bounds already ensure a flat child pyramid is
nested, since the old and new walls have the same aperture. -/
theorem flatWindow_subset_parent {q : Square} (hq : q ∈ flatCatalog) :
    flatWindow q ⊆ horizontalPyramid := by
  rintro _ ⟨x,hx,rfl⟩ j
  let c := squareCenter flatVertex q
  let w := octadicScale q.level
  have hw : 0 < w := octadicScale_pos _
  have hcoord : ((intrinsicPlacement flatVertex q).chart x).ofLp j.castSucc =
      c.ofLp j+w*x.ofLp j.castSucc := by
    change (planeEmbed c).ofLp j.castSucc+w*x.ofLp j.castSucc = _
    have hp : (planeEmbed c).ofLp j.castSucc = c.ofLp j := by
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) c.ofLp 0 j.castSucc = _
      exact Fin.snoc_castSucc _ _ _
    rw [hp]
  have hheight : ((intrinsicPlacement flatVertex q).chart x).ofLp 2 = w*x.ofLp 2 := by
    change (planeEmbed c).ofLp 2+w*x.ofLp 2 = _
    have hz : (planeEmbed c).ofLp 2 = 0 := by
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) c.ofLp 0 (Fin.last 2) = 0
      exact Fin.snoc_last _ _
    rw [hz,zero_add]
  have hmargin := flat_center_margin hq j
  change |c.ofLp j|+w/2 ≤ _ at hmargin
  have htri := abs_add_le (c.ofLp j) (w*x.ofLp j.castSucc)
  rw [abs_mul,abs_of_pos hw] at htri
  have hgap : w*(1/2-|x.ofLp j.castSucc|) ≤ 1/2-|c.ofLp j+w*x.ofLp j.castSucc| := by
    nlinarith only [htri,hmargin]
  have hl := mul_lt_mul_of_pos_left (hx j) hw
  change |((intrinsicPlacement flatVertex q).chart x).ofLp 2| <
    (1/5:ℝ)*(1/2-|((intrinsicPlacement flatVertex q).chart x).ofLp j.castSucc|)
  rw [hcoord,hheight,abs_mul,abs_of_pos hw]
  have hbound := mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 1/5 by norm_num)
  nlinarith only [hl,hbound]

theorem flatWindows_disjoint {q r : Square} (hq : q ∈ flatCatalog) (hr : r ∈ flatCatalog) (hne : q ≠ r) :
    Disjoint (flatWindow q) (flatWindow r) := by
  simpa only [flatWindow,image_id] using (sameFacet_windows_disjoint hq hr hne id Function.injective_id)

noncomputable def flatLocalFacetGeometry {q : Square} (hq : q ∈ flatCatalog) :
    LocalFacetGeometry CapProfile.flat (intrinsicPlacement flatVertex q) where
  cell := (0 : Fin 1)
  nested := flatWindow_subset_parent hq
  projected := fun _ _ => mem_univ _
  center := by
    change 0 = Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter flatVertex q).ofLp 0 (Fin.last 2)
    rw [Fin.snoc_last]
  normalScale := 1
  normalScale_pos := one_pos
  normal := by
    intro x
    change x.ofLp 2 - (0 : Ambient 2 →ₗ[ℝ] ℝ) (dropLast x) = 1*x.ofLp 2
    simp

/-- A local mark records its square and, for the high symbol, the exact
marked R42 facet. The two cases have disjoint types. -/
abbrev Mark := Square ⊕ (FacetIndex × Square)

namespace Mark

def level : Mark → ℕ
  | .inl q => q.level
  | .inr (_,q) => q.level

def admitted (h : NodeIndex → ℝ) : Mark → Prop
  | .inl q => q ∈ flatCatalog
  | .inr (i,q) => q ∈ OrientedFacetWindows.catalog h i

def high : Mark → Prop
  | .inl _ => False
  | .inr _ => True

noncomputable def placement (h : NodeIndex → ℝ) : Mark → OctadicPlacement
  | .inl q => intrinsicPlacement flatVertex q
  | .inr (i,q) => OrientedFacetWindows.windowPlacement h i q

theorem placement_level (h : NodeIndex → ℝ) (m : Mark) : (m.placement h).exponent = m.level := by
  rcases m with q | ⟨i,q⟩ <;> rfl

theorem level_pos {h : NodeIndex → ℝ} {m : Mark} (hm : m.admitted h) : 0 < m.level := by
  rcases m with q | ⟨i,q⟩
  · exact hm.1.1
  · exact hm.1.1

end Mark

abbrev FlatAt (k : ℕ) := {q : Square // q.level = k+1 ∧ q ∈ flatCatalog}

abbrev FacetAt (h : NodeIndex → ℝ) (k : ℕ) (i : FacetIndex) :=
  {q : Square // q.level = k+1 ∧ q ∈ OrientedFacetWindows.catalog h i}

abbrev MarksAt (h : NodeIndex → ℝ) (k : ℕ) := {m : Mark // m.level = k+1 ∧ m.admitted h}

/-- Each width layer enumerates exactly the flat catalog and all the
central and ring catalogs. Validity will select one of these symbols
using only the parent's symbolic depth. -/
def marksAtEquiv (h : NodeIndex → ℝ) (k : ℕ) :
    MarksAt h k ≃ FlatAt k ⊕ (Σ i : FacetIndex, FacetAt h k i) where
  toFun
    | ⟨.inl q,hq⟩ => .inl ⟨q,hq⟩
    | ⟨.inr (i,q),hq⟩ => .inr ⟨i,⟨q,hq⟩⟩
  invFun
    | .inl ⟨q,hq⟩ => ⟨.inl q,hq⟩
    | .inr ⟨i,⟨q,hq⟩⟩ => ⟨.inr (i,q),hq⟩
  left_inv := by rintro ⟨q,hq⟩; rcases q with q | ⟨i,q⟩ <;> rfl
  right_inv := by rintro (⟨q,hq⟩ | ⟨i,⟨q,hq⟩⟩) <;> rfl

instance marksAt_finite (h : NodeIndex → ℝ) (k : ℕ) : Finite (MarksAt h k) := by
  let _ : Finite (FlatAt k) := (flatCatalog_finite_level (k+1)).to_subtype
  let _ (i : FacetIndex) : Finite (FacetAt h k i) := (OrientedFacetWindows.catalog_finite_level h i (k+1)).to_subtype
  exact Finite.of_injective _ (marksAtEquiv h k).injective

noncomputable instance marksAt_fintype (h : NodeIndex → ℝ) (k : ℕ) : Fintype (MarksAt h k) :=
  Fintype.ofFinite _

noncomputable def count (h : NodeIndex → ℝ) (k : ℕ) : ℕ := Fintype.card (MarksAt h k)

noncomputable def indexEquiv (h : NodeIndex → ℝ) (k : ℕ) : MarksAt h k ≃ Fin (count h k) :=
  Fintype.equivFin _

noncomputable def mark (h : NodeIndex → ℝ) (a : Label (count h)) : Mark :=
  ((indexEquiv h a.1).symm a.2).val

theorem mark_level (h : NodeIndex → ℝ) (a : Label (count h)) :
    (mark h a).level = a.1+1 := ((indexEquiv h a.1).symm a.2).property.1

theorem mark_admitted (h : NodeIndex → ℝ) (a : Label (count h)) :
    (mark h a).admitted h := ((indexEquiv h a.1).symm a.2).property.2

theorem mark_injective (h : NodeIndex → ℝ) : Function.Injective (mark h) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ he
  have hk : k = l := Nat.succ.inj ((mark_level h ⟨k,a⟩).symm.trans ((congrArg Mark.level he).trans (mark_level h ⟨l,b⟩)))
  subst l
  have hab : a = b := (indexEquiv h k).symm.injective (Subtype.ext he)
  rw [hab]

theorem mark_exists (h : NodeIndex → ℝ) {m : Mark} (hm : m.admitted h) :
    ∃ a : Label (count h), mark h a = m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Mark.level_pos hm).ne'
  let item : MarksAt h k := ⟨m,hk,hm⟩
  refine ⟨⟨k,indexEquiv h k item⟩,?_⟩
  exact congrArg Subtype.val ((indexEquiv h k).symm_apply_apply item)

def allowed (h : NodeIndex → ℝ) (p : ℝ) (w : Word (count h)) (a : Label (count h)) : Prop :=
  (mark h a).high ↔ highLabel p w.length

theorem allowed_nonempty (h : NodeIndex → ℝ) (p : ℝ) (w : Word (count h)) : ∃ a, allowed h p w a := by
  by_cases hp : highLabel p w.length
  · let i : FacetIndex := .inr (0,false)
    obtain ⟨q,hq⟩ := OrientedFacetWindows.catalog_nonempty h i
    obtain ⟨a,ha⟩ := mark_exists h (m := .inr (i,q)) hq
    refine ⟨a,?_⟩
    rw [allowed,ha]
    exact ⟨fun _ => hp,fun _ => trivial⟩
  · obtain ⟨q,hq⟩ := flatCatalog_nonempty
    obtain ⟨a,ha⟩ := mark_exists h (m := .inl q) hq
    refine ⟨a,?_⟩
    rw [allowed,ha]
    exact ⟨False.elim,hp⟩

def rules (h : NodeIndex → ℝ) (p : ℝ) : Rules (count h) where
  allowed := allowed h p
  noTerminal w _ := allowed_nonempty h p w

noncomputable def layout (h : NodeIndex → ℝ) (p : ℝ) : Layout (rules h p) where
  childChart _ a := (mark h a).placement h
  exponent _ a := ((mark h a).placement_level h).trans (mark_level h a)

/-- The exact tapered zero supplies these bounds. The phase-jet and
rounding estimates supply the slope of the finished central triangles. -/
structure GeneratorBounds (tapered : Ambient 2 → ℝ) : Prop where
  nonpos : ∀ x, tapered x ≤ 0
  depth : ∀ x, -(2*(Certificate.eps:ℝ)) ≤ tapered x
  support : TaperedSupport tapered
  centralSlope : ∀ k : TriangleIndex, ∀ x y,
    |markedHeight (roundedNodeHeight tapered) (.inl k) x-markedHeight (roundedNodeHeight tapered) (.inl k) y|
      ≤ (Certificate.slope:ℝ)*dist x y

noncomputable def positiveProfile {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) : CapProfile :=
  roundedProfile tapered B.nonpos B.support

theorem highWindows_disjoint (h : NodeIndex → ℝ)
    (hL : ∀ k : TriangleIndex, ∀ x y, |markedHeight h (.inl k) x-markedHeight h (.inl k) y| ≤
      (Certificate.slope:ℝ)*dist x y)
    {i j : FacetIndex} {q r : Square}
    (hq : q ∈ OrientedFacetWindows.catalog h i) (hr : r ∈ OrientedFacetWindows.catalog h j)
    (hne : (i,q) ≠ (j,r)) :
    Disjoint (OrientedFacetWindows.window h i q) (OrientedFacetWindows.window h j r) := by
  by_cases he : i = j
  · subst j
    exact OrientedFacetWindows.same_facet_windows_disjoint h i hq hr (fun hqr => hne (congrArg (i, ·) hqr))
  · exact OrientedFacetWindows.different_facet_windows_disjoint h he hq hr
      (OrientedFacetWindows.marked_slope_of_central h hL i)
      (OrientedFacetWindows.marked_slope_of_central h hL j)

/-- The concrete sites instantiate the local hypotheses of the existing
global ancestry and sibling-separation construction. -/
noncomputable def geometry {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    (layout (roundedNodeHeight tapered) p).Geometry p (positiveProfile B) where
  facets := by
    intro w a ha
    let h := roundedNodeHeight tapered
    change (mark h a).high ↔ highLabel p w.val.length at ha
    have hm := mark_admitted h a
    change LocalFacetGeometry (profileAt p (positiveProfile B) w.val.length) ((mark h a).placement h)
    generalize he : mark h a = m at ha hm ⊢
    classical
    rcases m with q | ⟨i,q⟩
    · have hlo : ¬ highLabel p w.val.length := ha.mpr
      simpa only [profileAt,ite_eq_right hlo,Mark.placement] using flatLocalFacetGeometry hm
    · have hhi : highLabel p w.val.length := ha.mp trivial
      simpa only [profileAt,ite_eq_left hhi,Mark.placement,positiveProfile] using
        (OrientedFacetWindows.roundedLocalFacetGeometry tapered i hm B.centralSlope B.depth B.nonpos B.support)
  siblings := by
    intro w a b ha hb hne
    let h := roundedNodeHeight tapered
    change (mark h a).high ↔ highLabel p w.val.length at ha
    change (mark h b).high ↔ highLabel p w.val.length at hb
    have hne' : mark h a ≠ mark h b := fun e => hne (mark_injective h e)
    have hqa := mark_admitted h a
    have hqb := mark_admitted h b
    change Disjoint (((mark h a).placement h).chart '' horizontalPyramid)
      (((mark h b).placement h).chart '' horizontalPyramid)
    generalize hea : mark h a = m at ha hqa hne' ⊢
    generalize heb : mark h b = n at hb hqb hne' ⊢
    rcases m with q | ⟨i,q⟩ <;> rcases n with r | ⟨j,r⟩
    · exact flatWindows_disjoint hqa hqb (fun e => hne' (congrArg Sum.inl e))
    · exact (ha.mpr (hb.mp trivial) : False).elim
    · exact (hb.mpr (ha.mp trivial) : False).elim
    · rw [Mark.placement,Mark.placement,← OrientedFacetWindows.window_eq_placement_image,
        ← OrientedFacetWindows.window_eq_placement_image]
      exact highWindows_disjoint h B.centralSlope hqa hqb (fun e => hne' (congrArg Sum.inr e))

noncomputable def tree (tapered : Ambient 2 → ℝ) (p : ℝ) : PlacedTree :=
  (layout (roundedNodeHeight tapered) p).numbered

/-- Compose physical charts along the address without consulting its
site number or the order used to resolve equal-width ties. -/
noncomputable def wordPlacement (h : NodeIndex → ℝ) (w : Word (count h)) : OctadicPlacement :=
  w.foldl (fun parent a => parent.child ((mark h a).placement h)) OctadicPlacement.unit

theorem wordPlacement_extend (h : NodeIndex → ℝ) (w : Word (count h)) (a : Label (count h)) :
    wordPlacement h (w ++ [a]) = (wordPlacement h w).child ((mark h a).placement h) := by
  rw [wordPlacement,List.foldl_append]
  rfl

theorem sitePlacement_eq_wordPlacement (h : NodeIndex → ℝ) (p : ℝ) (w : (rules h p).Address) :
    ((layout h p).numbered.site ((rules h p).index w)).placement = wordPlacement h w.val := by
  let R := rules h p
  let L := layout h p
  rcases w with ⟨w,hw⟩
  induction hw with
  | root =>
    have hindex : R.index R.root = 0 := by rw [← R.enumeration_zero,R.index_enumeration]
    change (L.numbered.site (R.index R.root)).placement = wordPlacement h []
    rw [hindex,L.numbered.site_zero]
    rfl
  | @child w a hw ha ih =>
    let parent : R.Address := ⟨w,hw⟩
    change (L.numbered.site (R.index (R.extend parent ha))).placement = wordPlacement h (w ++ [a])
    rw [L.numbered_site_extend parent ha,wordPlacement_extend]
    change (L.numbered.site (R.index parent)).placement.child ((mark h a).placement h) =
      (wordPlacement h w).child ((mark h a).placement h)
    rw [ih]

noncomputable def actual_localFacetGeometry {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hn : 0 < n) :
    LocalFacetGeometry (profileAt p (positiveProfile B) ((tree tapered p).site ((tree tapered p).parent n)).generation)
      ((tree tapered p).localPlacement n) := by
  let R := rules (roundedNodeHeight tapered) p
  let L := layout (roundedNodeHeight tapered) p
  let w := R.enumeration n
  let child := R.exists_parent_child w (R.enumeration_ne_root hn)
  let a := child.choose
  let ha := child.choose_spec.choose
  have he : w = R.extend (R.parent w) ha := child.choose_spec.choose_spec
  change LocalFacetGeometry
    (profileAt p (positiveProfile B) (L.numbered.site (R.index (R.parent w))).generation)
    (L.localAt w)
  rw [(L.site_metrics (R.parent w)).2, (congrArg L.localAt he).trans (L.localAt_extend _ ha)]
  exact (geometry B p).facets (R.parent w) a ha

theorem facetIncidence {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    FacetIncidence p (positiveProfile B) (tree tapered p) := (geometry B p).facetIncidence

/-- The width clock is determined by the positive relative exponents
along the address, independently of the high/low schedule. -/
theorem site_width (tapered : Ambient 2 → ℝ) (p : ℝ) (w : (rules (roundedNodeHeight tapered) p).Address) :
    octadicScale ((tree tapered p).site ((rules (roundedNodeHeight tapered) p).index w)).placement.exponent =
      ((8:ℝ)^OrganizedSites.level w.val)⁻¹ := by
  have hh := ((layout (roundedNodeHeight tapered) p).site_metrics w).1
  change ((tree tapered p).site ((rules (roundedNodeHeight tapered) p).index w)).placement.exponent = _ at hh
  rw [hh]
  rfl

theorem child_width (tapered : Ambient 2 → ℝ) (p : ℝ) (w : (rules (roundedNodeHeight tapered) p).Address)
    {a : Label (count (roundedNodeHeight tapered))} (ha : (rules (roundedNodeHeight tapered) p).allowed w.val a) :
    octadicScale ((tree tapered p).site ((rules (roundedNodeHeight tapered) p).index
      ((rules (roundedNodeHeight tapered) p).extend w ha))).placement.exponent =
    octadicScale ((tree tapered p).site ((rules (roundedNodeHeight tapered) p).index w)).placement.exponent *
      octadicScale (a.1+1) := by
  rw [site_width,site_width]
  change octadicScale (OrganizedSites.level (w.val ++ [a])) =
    octadicScale (OrganizedSites.level w.val) * octadicScale (a.1+1)
  rw [level_append,level_singleton,octadicScale_add]

theorem site_log_width (tapered : Ambient 2 → ℝ) (p : ℝ) (w : (rules (roundedNodeHeight tapered) p).Address) :
    -Real.log (octadicScale ((tree tapered p).site
      ((rules (roundedNodeHeight tapered) p).index w)).placement.exponent) =
      (OrganizedSites.level w.val : ℝ) * Real.log 8 := by
  rw [site_width,Real.log_inv,Real.log_pow,neg_neg]

theorem physical_width_cutoff (tapered : Ambient 2 → ℝ) (p : ℝ) (N : ℕ) :
    ∃ k, ∀ n, n < k ↔ ((tree tapered p).site n).placement.exponent ≤ N :=
  (layout (roundedNodeHeight tapered) p).exists_physical_cutoff N

noncomputable def mixedGraft {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    Set (Ambient 3) := graft p (positiveProfile B) (tree tapered p).site

/-- The limiting graft is the union indexed by valid words with their
intrinsic placements and generation profiles. The expression on the
right contains no chronological rank or choice of tie order. -/
theorem mixedGraft_eq_address_union {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    mixedGraft B p = ⋃ w : (rules (roundedNodeHeight tapered) p).Address,
      (wordPlacement (roundedNodeHeight tapered) w.val).chart ''
        graphCap (profileAt p (positiveProfile B) w.val.length) := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let piece (w : R.Address) := (wordPlacement h w.val).chart '' graphCap (profileAt p (positiveProfile B) w.val.length)
  have hp (w : R.Address) : siteCap p (positiveProfile B) (L.numbered.site (R.index w)) = piece w := by
    unfold siteCap piece
    rw [sitePlacement_eq_wordPlacement h p w,(L.site_metrics w).2]
  change (⋃ n, graftStage p (positiveProfile B) L.numbered.site n) = ⋃ w, piece w
  apply le_antisymm
  · apply iUnion_subset
    intro n
    induction n with
    | zero => exact empty_subset _
    | succ n ih =>
      change graftStage p (positiveProfile B) L.numbered.site n ∪
        siteCap p (positiveProfile B) (L.numbered.site n) ⊆ _
      refine union_subset ih ?_
      have he := hp (R.enumeration n)
      rw [R.index_enumeration] at he
      rw [he]
      exact subset_iUnion piece (R.enumeration n)
  · apply iUnion_subset
    intro w
    rw [← hp]
    have hcap : siteCap p (positiveProfile B) (L.numbered.site (R.index w)) ⊆
        graftStage p (positiveProfile B) L.numbered.site (R.index w+1) := subset_union_right
    exact hcap.trans (subset_iUnion _ (R.index w+1))

theorem actual_stage_flat {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    fluidStage p (positiveProfile B) (tree tapered p).site n ∩ siteWindow ((tree tapered p).site n) =
      siteOldFluid ((tree tapered p).site n) := (facetIncidence B p).actual_stage_flat n

theorem mixedGraft_topology {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    let G := mixedGraft B p
    G ⊆ horizontalPyramid ∧ IsOpen G ∧ IsPreconnected G ∧
    IsOpen (horizontalRoot G) ∧ IsPreconnected (horizontalRoot G) :=
  (facetIncidence B p).physical_graft_topology

theorem actual_stage_exit_convergence {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    ∀ᵐ w ∂rootExperiment, Tendsto (fun n => rootObservation (fluidStage p (positiveProfile B)
      (tree tapered p).site n) w) atTop (𝓝 (rootObservation (horizontalRoot (mixedGraft B p)) w)) :=
  physical_stage_exit_convergence p (positiveProfile B) (tree tapered p).site (facetIncidence B p).inside_root

noncomputable def mixedBox {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    Set (Ambient 3) := cube ∪ ⋃ f, faceChart f ⁻¹' mixedGraft B p

/-- Six copies of the actual mixed graft form one ordinary bounded,
connected domain with its deterministic center pole. -/
theorem mixedBox_topology {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    IsOpen (mixedBox B p) ∧ IsConnected (mixedBox B p) ∧
      Bornology.IsBounded (mixedBox B p) ∧ (0 : Ambient 3) ∈ mixedBox B p := by
  let G := mixedGraft B p
  let additions (f : Face) := faceChart f ⁻¹' G
  obtain ⟨hG,_,_,hU,hconn⟩ := mixedGraft_topology B p
  have hpre (f : Face) : faceChart f ⁻¹' horizontalRoot G = inward f ∪ additions f := by
    rw [horizontalRoot,preimage_union,faceChart_preimage_upperHalfSpace]
  have hpyr (f : Face) : additions f ⊆ pyramid f := by
    rw [← faceChart_preimage_horizontalPyramid]
    exact preimage_mono hG
  have ho (f : Face) : IsOpen (inward f ∪ additions f) := by
    rw [← hpre]
    exact hU.preimage (faceChart_isometry f).continuous
  have hc (f : Face) : IsPreconnected (inward f ∪ additions f) := by
    rw [← hpre]
    exact hconn.preimage_of_isOpenMap (faceChart_isometry f).injective
      (faceChartEquiv f).toHomeomorph.isOpenMap (fun z _ => faceChart_surjective f z)
  exact ⟨isOpen_box additions hpyr ho,
    isConnected_box additions (fun f => isPreconnected_singleFace (hpyr f) (hc f)),
    isBounded_box additions hpyr, Or.inl center_mem_cube⟩

theorem mixedBox_actual_exit {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    ∀ᵐ γ ∂euclideanWiener 3 0, exitTime (mixedBox B p) γ ≠ ⊤ :=
  euclideanWiener_ae_finiteExit (by decide) 0 (mixedBox_topology B p).2.2.1

theorem mixedBox_harmonicMeasure {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    IsProbabilityMeasure (harmonicMeasure (mixedBox B p) 0) ∧
      harmonicMeasure (mixedBox B p) 0 (frontier (mixedBox B p))ᶜ = 0 := by
  obtain ⟨hOpen,_,hBound,hPole⟩ := mixedBox_topology B p
  exact ⟨harmonicMeasure_isProbabilityMeasure (by decide) 0 hOpen hBound,
    harmonicMeasure_frontier_compl hOpen hPole⟩

noncomputable def pstar (χ₀ χ₁ h₁ : ℝ) : ℝ :=
  density endpoint (2*χ₀) χ₀ h₁ χ₁

theorem pstar_bounds {χ₀ χ₁ h₁ : ℝ} (h₀ : 0 < χ₀) (hχ : 0 < χ₁)
    (h₁' : endpoint*χ₁ < h₁) : 0 < pstar χ₀ χ₁ h₁ ∧ pstar χ₀ χ₁ h₁ < 1 := by
  have hlow := mul_lt_mul_of_pos_right two_lt_endpoint h₀
  exact ⟨div_pos (sub_pos.mpr hlow) (add_pos (sub_pos.mpr hlow) (sub_pos.mpr h₁')),
    (calibration hlow.le h₁' h₀ hχ).2.1⟩

/-- The calibrated physical box uses the ordinary center-pole exit
experiment. Its dimension follows once the mixed root has the stated
cylinder estimates for that experiment. -/
theorem mixedBox_endpoint_of_actual_cylinders {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (trace : ∀ᵐ z ∂horizontalRootMeasure (mixedGraft B (pstar χ₀ χ₁ h₁)),
      CylinderEstimates (horizontalRootMeasure (mixedGraft B (pstar χ₀ χ₁ h₁))) z
        (pstar χ₀ χ₁ h₁) (2*χ₀) h₁ χ₀ χ₁) :
    let D := mixedBox B (pstar χ₀ χ₁ h₁)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint :=
  (facetIncidence B (pstar χ₀ χ₁ h₁)).center_box_endpoint_of_physical_cylinders c₀ c₁ surplus rfl trace

end ABG4.PhysicalMixedLayout
