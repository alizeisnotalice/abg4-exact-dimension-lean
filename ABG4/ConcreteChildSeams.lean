module

public import ABG4.PhysicalMixedLayout
public import ABG4.WhitneyWidthGeometry
public import Harmonic.OrthogonalProjection
public import Harmonic.LocalExitComparison
public import Harmonic.PlanarExit
public import Harmonic.VaryingDomains
public import Harmonic.WallPowerComparison

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Set Filter MeasureTheory Harmonic OrganizedSites PhysicalStage OctadicWhitney RoundedGenerator SixFaces
open scoped Topology

/-- Full affine lines, allowing coinciding endpoints for singleton seams. -/
def seamLine {E : Type*} [AddCommGroup E] [Module ℝ E] (q r : E) : Set E :=
  range (AffineMap.lineMap q r : ℝ →ᵃ[ℝ] E)

/-- A set covered by countably many full affine lines. -/
def CountableLineCover {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ L : Set (E × E), L.Countable ∧ S ⊆ ⋃ p ∈ L, seamLine p.1 p.2

namespace CountableLineCover

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {S T : Set E}

theorem mono (h : CountableLineCover T) (hST : S ⊆ T) : CountableLineCover S := by
  obtain ⟨L, hL, hT⟩ := h
  exact ⟨L, hL, hST.trans hT⟩

theorem line (q r : E) : CountableLineCover (seamLine q r) := by
  refine ⟨{(q,r)}, countable_singleton _, ?_⟩
  intro x hx
  exact mem_iUnion₂.mpr ⟨(q,r), mem_singleton _, hx⟩

theorem iUnion {I : Type*} [Countable I] {A : I → Set E}
    (hA : ∀ i, CountableLineCover (A i)) : CountableLineCover (⋃ i, A i) := by
  classical
  choose L hc h using hA
  refine ⟨⋃ i, L i, countable_iUnion hc, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp (h i hi)
  exact mem_iUnion₂.mpr ⟨p, mem_iUnion.mpr ⟨i, hp⟩, he⟩

theorem union (hS : CountableLineCover S) (hT : CountableLineCover T) :
    CountableLineCover (S ∪ T) := by
  obtain ⟨L, hL, h⟩ := hS
  obtain ⟨M, hM, g⟩ := hT
  refine ⟨L ∪ M, hL.union hM, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion₂.mpr ⟨p, Or.inl hp, he⟩
  · obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp (g hx)
    exact mem_iUnion₂.mpr ⟨p, Or.inr hp, he⟩

theorem image (h : CountableLineCover S) (f : E →ᵃ[ℝ] F) :
    CountableLineCover (f '' S) := by
  obtain ⟨L,hL,hS⟩ := h
  refine ⟨(fun p : E × E => (f p.1, f p.2)) '' L, hL.image _, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,⟨t,rfl⟩⟩ := mem_iUnion₂.mp (hS hx)
  refine mem_iUnion₂.mpr ⟨(f p.1, f p.2), ⟨p,hp,rfl⟩, t, ?_⟩
  exact (f.apply_lineMap p.1 p.2 t).symm

end CountableLineCover

theorem mem_seamLine_iff {q r x : Ambient 3} :
    x ∈ seamLine q r ↔ x-q ∈ ℝ ∙ (r-q) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply_module', ht, sub_add_cancel]⟩

private theorem isClosed_seamLine (q r : Ambient 3) : IsClosed (seamLine q r) := by
  have he : seamLine q r = (fun x => x - q) ⁻¹' (ℝ ∙ (r-q) : Submodule ℝ (Ambient 3)) :=
    Set.ext fun _ => mem_seamLine_iff
  rw [he]
  exact (ℝ ∙ (r-q) : Submodule ℝ (Ambient 3)).isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

private theorem harmonicMeasure_seamLine_null {D : Set (Ambient 3)} (hD : IsOpen D)
    {p q r : Ambient 3} (hr : r ≠ q) (hp : p ∉ seamLine q r) :
    harmonicMeasure D p (seamLine q r) = 0 := by
  rw [harmonicMeasure_apply_eq_exitEvent p hD (isClosed_seamLine q r).measurableSet,
    measure_eq_zero_iff_ae_notMem]
  have h := euclideanWiener_ae_avoids_affineLine (sub_ne_zero.mpr hr)
    (fun hs => hp (mem_seamLine_iff.mpr hs))
  exact h.mono fun γ hγ he => hγ (exitTime D γ).toNNReal (mem_seamLine_iff.mp he.2)

theorem planarEntranceMeasure_seamLine_null {D : Set (Ambient 3)} (hD : IsOpen D)
    (hSub : upperHalfSpace 2 ⊆ D) {a : ℝ} (hLower : ∀ x ∈ D, a ≤ x.ofLp 2)
    (q r : Ambient 3) : planarEntranceMeasure hD (seamLine q r) = 0 := by
  suffices good : ∀ r ≠ q, planarEntranceMeasure hD (seamLine q r) = 0 by
    by_cases hr : r = q
    · obtain ⟨r', hr'⟩ := exists_ne q
      exact measure_mono_null (by
        rintro _ ⟨t,rfl⟩
        refine ⟨0,?_⟩
        simp [hr]) (good r' hr')
    · exact good r hr
  intro r hr
  have hp : ∃ p ∈ upperHalfSpace 2, p ∉ seamLine q r := by
    by_contra! h
    let S : Submodule ℝ (Ambient 3) := ℝ ∙ (r-q)
    let V : Set (Ambient 3) := (fun x => x + q) ⁻¹' upperHalfSpace 2
    have hVopen : IsOpen V := (isOpen_upperHalfSpace 2).preimage
      (continuous_id.add continuous_const)
    have hVS : V ⊆ S := by
      intro x hx
      have hx' : x + q ∈ seamLine q r := h _ hx
      have hh := mem_seamLine_iff.mp hx'
      rw [add_sub_cancel_right] at hh
      exact hh
    have hV : V.Nonempty := by
      let p : Ambient 3 := WithLp.toLp 2 (fun _ => 1)
      exact ⟨p - q, by
        change p - q + q ∈ upperHalfSpace 2
        rw [sub_add_cancel]
        change (0 : ℝ) < 1
        exact one_pos⟩
    have hTop := S.eq_top_of_nonempty_interior'
      (hV.mono (interior_maximal hVS hVopen))
    have hRank := congrArg (fun K : Submodule ℝ (Ambient 3) => Module.finrank ℝ K) hTop
    have hrankS : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr hr)
    rw [hrankS, finrank_top] at hRank
    norm_num at hRank
  obtain ⟨p, hp, hq⟩ := hp
  rw [planarEntranceMeasure_apply hD (isClosed_seamLine q r).measurableSet]
  exact (harmonicMeasure_null_iff_planar_entrance hD hSub hLower p hp
      (isClosed_seamLine q r).measurableSet).1 (harmonicMeasure_seamLine_null hD hr hq)

theorem planarEntranceMeasure_null_of_lineCover {D S : Set (Ambient 3)} (hD : IsOpen D)
    (hSub : upperHalfSpace 2 ⊆ D) {a : ℝ} (hLower : ∀ x ∈ D, a ≤ x.ofLp 2)
    (hS : CountableLineCover S) : planarEntranceMeasure hD S = 0 := by
  obtain ⟨L, hL, hS⟩ := hS
  refine measure_mono_null hS ?_
  let _ := hL.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun p => planarEntranceMeasure_seamLine_null hD hSub hLower
    p.val.1 p.val.2

theorem normalizeOn_planarEntranceMeasure_null_of_lineCover {D S : Set (Ambient 3)}
    (hD : IsOpen D) (hSub : upperHalfSpace 2 ⊆ D) {a : ℝ}
    (hLower : ∀ x ∈ D, a ≤ x.ofLp 2) (A : Set (Ambient 3)) (hS : CountableLineCover S) :
    normalizeOn (planarEntranceMeasure hD) A S = 0 := by
  rw [normalizeOn, smul_apply]
  have hNull := planarEntranceMeasure_null_of_lineCover hD hSub hLower hS
  have hRestrict := Measure.restrict_le_self (μ := planarEntranceMeasure hD) (s := A) S
  rw [hNull] at hRestrict
  rw [nonpos_iff_eq_zero.mp hRestrict, smul_zero]

private theorem planar_fiber_subset_line (f : Ambient 2 →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0)
    (c : ℝ) : ∃ q r, {x | f x = c} ⊆ seamLine q r := by
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hk : Module.finrank ℝ (LinearMap.ker f.linear) = 1 := by simpa using hker
  obtain ⟨v, hv, hv₀⟩ := (LinearMap.ker f.linear).ne_bot_iff.mp
    (Submodule.isAtom_iff_finrank_eq_one.mpr hk).ne_bot
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hk hv hv₀
  have hsurj := LinearMap.surjective hf
  obtain ⟨q,hq⟩ := hsurj (c-f 0)
  have hq' : f q = c := by
    rw [show f q = f.linear q + f 0 from congrFun f.decomp q, hq, sub_add_cancel]
  refine ⟨q, q+v, ?_⟩
  intro x hx
  have hx' : x-q ∈ LinearMap.ker f.linear := by
    rw [LinearMap.mem_ker]
    change f.linear (x -ᵥ q) = 0
    rw [AffineMap.linear_apply_vsub]
    change f x - f q = 0
    exact sub_eq_zero.mpr (hx.trans hq'.symm)
  rw [hspan, Submodule.mem_span_singleton] at hx'
  obtain ⟨t,ht⟩ := hx'
  exact ⟨t, by rw [AffineMap.lineMap_apply_module',add_sub_cancel_left,ht,sub_add_cancel]⟩

private theorem planar_fiber_lineCover (f : Ambient 2 →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0)
    (c : ℝ) : CountableLineCover {x | f x = c} := by
  obtain ⟨q,r,hqr⟩ := planar_fiber_subset_line f hf c
  exact (CountableLineCover.line q r).mono hqr

private def coordAffine (j : Fin 2) : Ambient 2 →ᵃ[ℝ] ℝ :=
  (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) j).toAffineMap

@[simp] private theorem coordAffine_apply (j : Fin 2) (x : Ambient 2) :
    coordAffine j x = x.ofLp j := rfl

private theorem coordAffine_linear_ne_zero (j : Fin 2) : (coordAffine j).linear ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h (WithLp.toLp 2 (fun _ => (1 : ℝ)))
  exact one_ne_zero he

private theorem gridLines_lineCover (origin : Ambient 2) : CountableLineCover (gridLines origin) := by
  let G (a : ℕ × Fin 2 × ℤ) : Set (Ambient 2) :=
    {x | coordAffine a.2.1 x = origin.ofLp a.2.1 + (a.2.2 : ℝ)*octadicScale a.1}
  apply (CountableLineCover.iUnion (A := G) fun a =>
    planar_fiber_lineCover _ (coordAffine_linear_ne_zero a.2.1) _).mono
  rintro x ⟨k,_,j,m,h⟩
  exact mem_iUnion.mpr ⟨(k,j,m),h⟩

noncomputable def chartAffine (s : OctadicPlacement) : Ambient 3 →ᵃ[ℝ] Ambient 3 :=
  AffineMap.const ℝ _ s.center + (octadicScale s.exponent • s.frame.toLinearEquiv.toLinearMap).toAffineMap

@[simp] theorem chartAffine_apply (s : OctadicPlacement) (z : Ambient 3) :
    chartAffine s z = s.chart z := rfl

private noncomputable def frameAffine (f : Ambient 2 →ᵃ[ℝ] ℝ) (x₀ : Ambient 2) :
    Ambient 3 →ᵃ[ℝ] Ambient 3 :=
  AffineMap.const ℝ _ (graphLift f x₀) +
    (OrientedFacetWindows.frameEquiv f).toLinearEquiv.toLinearMap.toAffineMap

@[simp] private theorem frameAffine_apply (f : Ambient 2 →ᵃ[ℝ] ℝ) (x₀ : Ambient 2) (z : Ambient 3) :
    frameAffine f x₀ z = OrientedFacetWindows.frameAt f x₀ z := rfl

private noncomputable def graphAffine (f : Ambient 2 →ᵃ[ℝ] ℝ) : Ambient 2 →ᵃ[ℝ] Ambient 3 :=
  (WithLp.linearEquiv 2 ℝ ((i : Fin 3) → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi (Fin.snoc (α := fun _ : Fin 3 => Ambient 2 →ᵃ[ℝ] ℝ) coordAffine f))

@[simp] private theorem graphAffine_apply (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    graphAffine f x = graphLift f x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ : Fin 3 => Ambient 2 →ᵃ[ℝ] ℝ) coordAffine f (Fin.last 2) x = Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) (Fin.last 2)
    rw [Fin.snoc_last,Fin.snoc_last]
  · change Fin.snoc (α := fun _ : Fin 3 => Ambient 2 →ᵃ[ℝ] ℝ) coordAffine f j.castSucc x = Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) j.castSucc
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc,coordAffine_apply]

private theorem planeEmbed_affine : (graphAffine 0 : Ambient 2 → Ambient 3) = planeEmbed := by
  funext x
  rw [graphAffine_apply]
  rfl

private theorem graphLift_eq_of_height {f : Ambient 2 →ᵃ[ℝ] ℝ} {z : Ambient 3}
    (hz : z.ofLp 2 = f (dropLast z)) : graphLift f (dropLast z) = z := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast z).ofLp (f (dropLast z)) (Fin.last 2) = z.ofLp 2
    rw [Fin.snoc_last, hz]
  · change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast z).ofLp (f (dropLast z)) j.castSucc = z.ofLp j.castSucc
    rw [Fin.snoc_castSucc]
    rfl

private theorem planeEmbed_mem_intrinsicWindow {origin x : Ambient 2} {q : Square}
    (hx : x ∈ openSquare origin q) :
    planeEmbed x ∈ (intrinsicPlacement origin q).chart '' horizontalPyramid := by
  let s := intrinsicPlacement origin q
  let w := octadicScale q.level
  let y := s.chart.symm (planeEmbed x)
  have hpos := octadicScale_pos q.level
  have hlast : y.ofLp 2 = 0 := by
    change w⁻¹*((planeEmbed x).ofLp 2 - (planeEmbed (squareCenter origin q)).ofLp 2) = 0
    change w⁻¹*(Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (0:ℝ) (Fin.last 2) -
      Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter origin q).ofLp (0:ℝ) (Fin.last 2)) = 0
    simp only [Fin.snoc_last,sub_self,mul_zero]
  refine ⟨y,fun j => ?_, s.chart.apply_symm_apply _⟩
  have hcoord : y.ofLp j.castSucc = w⁻¹*(x.ofLp j - (lower origin q j+w/2)) := by
    change w⁻¹*(Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (0:ℝ) j.castSucc -
      Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter origin q).ofLp (0:ℝ) j.castSucc) = _
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    rfl
  have hbound := hx j
  change lower origin q j < x.ofLp j ∧ x.ofLp j < upper origin q j at hbound
  rw [upper_eq_lower_add_width] at hbound
  change |y.ofLp 2| < (1/5:ℝ)*(1/2 - |y.ofLp j.castSucc|)
  rw [hlast,abs_zero,hcoord]
  apply mul_pos (by norm_num)
  apply sub_pos.mpr
  rw [inv_mul_eq_div]
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ hpos).mpr
    change -(1/2:ℝ)*w < x.ofLp j - (lower origin q j+w/2)
    linarith only [hbound.1]
  · apply (div_lt_iff₀ hpos).mpr
    change x.ofLp j - (lower origin q j+w/2) < (1/2:ℝ)*w
    linarith only [hbound.2]

private theorem flat_graph_cover {z : Ambient 3} (hz : z ∈ horizontalPyramid)
    (hzero : z.ofLp 2 = 0) (hgrid : dropLast z ∉ gridLines flatVertex) :
    ∃ q ∈ flatCatalog, z ∈ flatWindow q := by
  have hInterior : dropLast z ∈ flatInterior := by
    apply (flatInterior_iff _).mpr
    intro j
    apply abs_lt.mp
    have hzj := hz j
    rw [hzero,abs_zero] at hzj
    change |z.ofLp j.castSucc| < (1/2:ℝ)
    exact sub_pos.mp (pos_of_mul_pos_right hzj (by norm_num))
  obtain ⟨q,hq,hx⟩ := flatCatalog_cover hInterior hgrid
  rw [← planeEmbed_dropLast_of_last_zero hzero]
  exact ⟨q,hq,planeEmbed_mem_intrinsicWindow hx⟩

private theorem oriented_graph_cover (h : NodeIndex → ℝ) (i : FacetIndex) {x : Ambient 2}
    (hx : x ∈ interior (markedCell i))
    (hgrid : (OrientedFacetWindows.planarChart (markedHeight h i) (OrientedFacetWindows.firstVertex i)).symm x
      ∉ gridLines 0) :
    ∃ q ∈ OrientedFacetWindows.catalog h i, graphLift (markedHeight h i) x ∈
      OrientedFacetWindows.window h i q := by
  let f := markedHeight h i
  let a := OrientedFacetWindows.firstVertex i
  let e := OrientedFacetWindows.planarChart f a
  have hnorm : e.symm x ∈ OrientedFacetWindows.normalizedInterior h i := by
    change e (e.symm x) ∈ interior (markedCell i)
    rwa [e.apply_symm_apply]
  obtain ⟨q,hq,hu⟩ := OrientedFacetWindows.catalog_cover h i hnorm hgrid
  refine ⟨q,hq,planeEmbed (e.symm x),planeEmbed_mem_intrinsicWindow hu,?_⟩
  rw [OrientedFacetWindows.frame_aligned]
  exact congrArg (graphLift f) (e.apply_symm_apply x)


private theorem finite_halfspace_seams {I : Type} [Finite I] (A : I → Ambient 2 →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (A i).linear ≠ 0) :
    ∃ q r : I → Ambient 2,
      {x | ∀ i, A i x ≤ 0} \ interior {x | ∀ i, A i x ≤ 0} ⊆
        ⋃ i, seamLine (q i) (r i) := by
  classical
  choose q r hline using fun i => planar_fiber_subset_line (A i) (hA i) 0
  refine ⟨q,r,?_⟩
  intro x hx
  by_cases heq : ∃ i, A i x = 0
  · obtain ⟨i,hi⟩ := heq
    exact mem_iUnion.mpr ⟨i,hline i hi⟩
  · exfalso
    apply hx.2
    let V := ⋂ i, {y | A i y < 0}
    have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
      isOpen_lt (A i).continuous_of_finiteDimensional continuous_const
    have hxV : x ∈ V := mem_iInter.mpr fun i =>
      lt_of_le_of_ne (hx.1 i) (fun hi => heq ⟨i,hi⟩)
    have hsub : V ⊆ {y | ∀ i, A i y ≤ 0} := by
      intro y hy i
      exact (mem_iInter.mp hy i : A i y < 0).le
    exact interior_maximal hsub hV hxV

private noncomputable def affinePair (u v : Ambient 2 →ᵃ[ℝ] ℝ) (p : ℝ × ℝ × ℝ) :
    Ambient 2 →ᵃ[ℝ] ℝ :=
  p.1 • u + p.2.1 • v + AffineMap.const ℝ _ p.2.2

@[simp] private theorem affinePair_apply (u v : Ambient 2 →ᵃ[ℝ] ℝ) (p : ℝ × ℝ × ℝ)
    (x : Ambient 2) : affinePair u v p x = p.1*u x + p.2.1*v x + p.2.2 := rfl

private theorem affinePair_linear_ne_zero {u v : Ambient 2 →ᵃ[ℝ] ℝ}
    (h : Function.Surjective fun x => (u x,v x)) (p : ℝ × ℝ × ℝ)
    (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0) : (affinePair u v p).linear ≠ 0 := by
  let f := affinePair u v p
  intro hz
  have hf (a b : ℝ) : p.1*a+p.2.1*b+p.2.2 = f 0 := by
    obtain ⟨x,hx⟩ := h (a,b)
    have ha : u x = a := congrArg Prod.fst hx
    have hb : v x = b := congrArg Prod.snd hx
    rw [← ha, ← hb, ← affinePair_apply]
    change f x = f 0
    have hdec : f x = f.linear x + f 0 := congrFun f.decomp x
    rw [hdec, hz, LinearMap.zero_apply, zero_add]
  have e₀ := hf 0 0
  have e₁ := hf 1 0
  have e₂ := hf 0 1
  simp only [mul_zero,mul_one,zero_add,add_zero] at e₀ e₁ e₂
  exact hp.elim (fun ha => ha (by linarith only [e₀,e₁])) (fun hb => hb (by linarith only [e₀,e₂]))

private theorem triangleCoords_surjective (i j : Fin meshSize) :
    Function.Surjective fun x => (cellCoordinate 0 i x, cellCoordinate 1 j x) := by
  rintro ⟨u,v⟩
  let τ := (Certificate.tau:ℝ)
  let c := (Certificate.c:ℝ)
  have ht : τ ≠ 0 := by norm_num [τ,Certificate.tau,Certificate.eps,Certificate.delta]
  use point (τ*(i.val+u)-c) (τ*(j.val+v)-c)
  apply Prod.ext
  · change cellCoordinate 0 i _ = u
    rw [cellCoordinate_apply,meshCoordinate_apply]
    change (τ*((i.val:ℝ)+u)-c+c)/τ-i.val = u
    field_simp [ht]
    ring
  · change cellCoordinate 1 j _ = v
    rw [cellCoordinate_apply,meshCoordinate_apply]
    change (τ*((j.val:ℝ)+v)-c+c)/τ-j.val = v
    field_simp [ht]
    ring

private def triangleCoefficients (b : Bool) : Fin 5 → ℝ × ℝ × ℝ :=
  ![(-1,0,0), (1,0,-1), (0,-1,0), (0,1,-1), if b then (-1,1,0) else (1,-1,0)]

private theorem triangle_boundary_five_lines (i j : Fin meshSize) (b : Bool) :
    ∃ q r : Fin 5 → Ambient 2, triangleCell (i,j,b) \ interior (triangleCell (i,j,b)) ⊆
        ⋃ k, seamLine (q k) (r k) := by
  let u := cellCoordinate 0 i
  let v := cellCoordinate 1 j
  let A k := affinePair u v (triangleCoefficients b k)
  have hA k : (A k).linear ≠ 0 := by
    apply affinePair_linear_ne_zero (triangleCoords_surjective i j)
    fin_cases k <;> cases b <;> norm_num [triangleCoefficients]
  have he : triangleCell (i,j,b) = {x | ∀ k, A k x ≤ 0} := by
    ext x
    change (u x ∈ Icc 0 1 ∧ v x ∈ Icc 0 1 ∧ if b then v x ≤ u x else u x ≤ v x)
      ↔ (∀ k, A k x ≤ 0)
    rw [mem_Icc,mem_Icc]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true] <;>
      norm_num [A,triangleCoefficients] <;> tauto
  rw [he]
  exact finite_halfspace_seams A hA

private noncomputable def ringPAffine (r : Fin 4) : Ambient 2 →ᵃ[ℝ] ℝ :=
  ![coordAffine 0,coordAffine 1,-coordAffine 0,-coordAffine 1] r

private noncomputable def ringQAffine (r : Fin 4) : Ambient 2 →ᵃ[ℝ] ℝ :=
  ![coordAffine 1,-coordAffine 0,-coordAffine 1,coordAffine 0] r

@[simp] private theorem ringPAffine_apply (r : Fin 4) (x : Ambient 2) :
    ringPAffine r x = ringP r x := by
  fin_cases r <;> simp [ringPAffine,ringP,xCoord,yCoord]

@[simp] private theorem ringQAffine_apply (r : Fin 4) (x : Ambient 2) :
    ringQAffine r x = ringQ r x := by
  fin_cases r <;> simp [ringQAffine,ringQ,xCoord,yCoord]

private theorem ringCoords_surjective (r : Fin 4) :
    Function.Surjective fun x => (ringPAffine r x, ringQAffine r x) := by
  rintro ⟨u,v⟩
  exact ⟨ringPoint r u v, by simp⟩

private noncomputable def ringCoefficients (b : Bool) : Fin 5 → ℝ × ℝ × ℝ :=
  let c := (Certificate.c : ℝ)
  let d := (1/2+c)/(1/2-c)
  ![(-1,0,c), (1,0,-1/2), (-1,-1,0), (-1,1,0),
    if b then (-d,1,d*c+c) else (d,-1,-(d*c+c))]

private theorem ring_boundary_five_lines (r₀ : Fin 4) (b : Bool) :
    ∃ q r : Fin 5 → Ambient 2, ringCell (r₀,b) \ interior (ringCell (r₀,b)) ⊆
        ⋃ k, seamLine (q k) (r k) := by
  let A k := affinePair (ringPAffine r₀) (ringQAffine r₀) (ringCoefficients b k)
  have hA k : (A k).linear ≠ 0 := by
    apply affinePair_linear_ne_zero (ringCoords_surjective r₀)
    fin_cases k <;> cases b <;> norm_num [ringCoefficients]
  have he : ringCell (r₀,b) = {x | ∀ k, A k x ≤ 0} := by
    ext x
    change ((Certificate.c:ℝ) ≤ ringP r₀ x ∧ ringP r₀ x ≤ 1/2 ∧
      -ringP r₀ x ≤ ringQ r₀ x ∧ ringQ r₀ x ≤ ringP r₀ x ∧
        if b then ringDiagonal r₀ x ≤ 0 else 0 ≤ ringDiagonal r₀ x) ↔ (∀ k, A k x ≤ 0)
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.forall_fin_succ,
      Fin.forall_fin_zero,and_true] <;>
      norm_num [A,ringCoefficients,ringDiagonal] <;>
      intro _ _ _ _ <;> constructor <;> intro hh <;> linarith only [hh]
  rw [he]
  exact finite_halfspace_seams A hA

/-- Each closed marked facet has its planar boundary on five affine lines. -/
theorem markedCell_boundary_five_lines (i : FacetIndex) :
    ∃ q r : Fin 5 → Ambient 2, markedCell i \ interior (markedCell i) ⊆
        ⋃ k, seamLine (q k) (r k) := by
  rcases i with ⟨i,j,b⟩ | ⟨r,b⟩
  · exact triangle_boundary_five_lines i j b
  · exact ring_boundary_five_lines r b


private noncomputable def flatCoefficients : Fin 5 → ℝ × ℝ × ℝ :=
  ![(-1,0,-1/2), (1,0,-1/2), (0,-1,-1/2), (0,1,-1/2), (1,0,-1/2)]

private theorem flat_boundary_five_lines :
    ∃ q r : Fin 5 → Ambient 2, frontier flatInterior ⊆ ⋃ k, seamLine (q k) (r k) := by
  let A k := affinePair (coordAffine 0) (coordAffine 1) (flatCoefficients k)
  let C : Set (Ambient 2) := {x | ∀ k, A k x ≤ 0}
  have hcoords : Function.Surjective
      (fun x => (coordAffine 0 x,coordAffine 1 x)) := by
    rintro ⟨u,v⟩
    exact ⟨point u v,rfl⟩
  have hA k : (A k).linear ≠ 0 := by
    apply affinePair_linear_ne_zero hcoords
    fin_cases k <;> norm_num [flatCoefficients]
  obtain ⟨q,r,hqr⟩ := finite_halfspace_seams A hA
  refine ⟨q,r,?_⟩
  have hC : IsClosed C := by
    change IsClosed {x | ∀ k, A k x ≤ 0}
    have he : {x | ∀ k, A k x ≤ 0} = ⋂ k, {x | A k x ≤ 0} := by ext x; simp
    rw [he]
    exact isClosed_iInter fun k => isClosed_le (A k).continuous_of_finiteDimensional continuous_const
  have hCeq : C = closedSquare flatVertex unitSquare := by
    ext x
    change (∀ k, A k x ≤ 0) ↔ (∀ j, x.ofLp j ∈ Icc (lower flatVertex unitSquare j)
      (upper flatVertex unitSquare j))
    rw [Fin.forall_fin_two]
    have hlo (j : Fin 2) : lower flatVertex unitSquare j = -(1/2:ℝ) := by
      fin_cases j <;> norm_num [flatVertex,unitSquare,lower,point]
    have hup (j : Fin 2) : upper flatVertex unitSquare j = (1/2:ℝ) := by
      rw [upper_eq_lower_add_width,hlo]
      norm_num [unitSquare,octadicScale]
    simp only [hlo,hup,mem_Icc,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    norm_num [A,flatCoefficients]
    have e (u : ℝ) : -u ≤ 1/2 ↔ -(1/2) ≤ u := by constructor <;> intro hu <;> linarith
    simp only [e]
    tauto
  intro x hx
  apply hqr
  have hi : interior C = flatInterior := hCeq ▸ interior_closedSquare flatVertex unitSquare
  refine ⟨closure_minimal (hi ▸ interior_subset) hC (frontier_subset_closure hx),?_⟩
  change x ∉ interior C
  simpa only [hi,flatInterior_open.interior_eq] using hx.2

private theorem marked_frontier_five_lines (i : FacetIndex) :
    ∃ q r : Fin 5 → Ambient 2, frontier (markedCell i) ⊆ ⋃ k, seamLine (q k) (r k) := by
  obtain ⟨q,r,hqr⟩ := markedCell_boundary_five_lines i
  rw [frontier,(markedCell_compact i).isClosed.closure_eq]
  exact ⟨q,r,hqr⟩

private theorem image_subset_iUnion_seamLines {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {I : Type*} {A : Set E}
    {q r : I → E} (hA : A ⊆ ⋃ i, seamLine (q i) (r i)) (f : E →ᵃ[ℝ] F) :
    f '' A ⊆ ⋃ i, seamLine (f (q i)) (f (r i)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,⟨t,rfl⟩⟩ := mem_iUnion.mp (hA hx)
  exact mem_iUnion.mpr ⟨i,t,(f.apply_lineMap (q i) (r i) t).symm⟩

/-- All flat and high child marks in one physical parent placement share
one finite family of affine lines covering their facet edges. -/
theorem all_mark_facetEdges_five_lines (h : NodeIndex → ℝ) (parent : OctadicPlacement) :
    ∃ q r : (Unit ⊕ FacetIndex) × Fin 5 → Ambient 3,
      ∀ m : Mark, parent.chart '' m.facetEdge h ⊆ ⋃ j, seamLine (q j) (r j) := by
  let X : Unit ⊕ FacetIndex → Set (Ambient 2)
    | .inl _ => frontier flatInterior
    | .inr i => frontier (markedCell i)
  let f : Unit ⊕ FacetIndex → Ambient 2 →ᵃ[ℝ] ℝ
    | .inl _ => 0
    | .inr i => markedHeight h i
  have hline (i) : ∃ q r : Fin 5 → Ambient 2, X i ⊆ ⋃ j, seamLine (q j) (r j) := by
    rcases i with _ | i
    · exact flat_boundary_five_lines
    · exact marked_frontier_five_lines i
  choose q r hqr using hline
  let F i := (chartAffine parent).comp (graphAffine (f i))
  refine ⟨fun ij => F ij.1 (q ij.1 ij.2), fun ij => F ij.1 (r ij.1 ij.2), ?_⟩
  intro m
  let idx : Unit ⊕ FacetIndex := m.elim (fun _ => .inl ()) (fun v => .inr v.1)
  have he : parent.chart '' m.facetEdge h = F idx '' X idx := by
    rcases m with s | ⟨i,s⟩
    · change parent.chart '' (planeEmbed '' frontier flatInterior) =
        (F (.inl ()) : Ambient 2 → Ambient 3) '' frontier flatInterior
      rw [Set.image_image]
      congr 1
      funext x
      rw [← planeEmbed_affine]
      simp only [F,AffineMap.comp_apply,chartAffine_apply]
      rfl
    · change parent.chart '' (graphLift (markedHeight h i) '' frontier (markedCell i)) =
        (F (.inr i) : Ambient 2 → Ambient 3) '' frontier (markedCell i)
      rw [Set.image_image]
      congr 1
      funext x
      simp [F,f]
  rw [he]
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (image_subset_iUnion_seamLines (hqr idx) (F idx) hx)
  exact mem_iUnion.mpr ⟨(idx,j),hj⟩


private noncomputable def localSeams (h : NodeIndex → ℝ) : Set (Ambient 3) :=
  (⋃ m : Mark, m.facetEdge h) ∪
    (graphAffine 0 '' gridLines flatVertex ∪
      ⋃ i : FacetIndex, ((frameAffine (markedHeight h i) (OrientedFacetWindows.firstVertex i)).comp
        (graphAffine 0)) '' gridLines 0)

private theorem localSeams_lineCover (h : NodeIndex → ℝ) : CountableLineCover (localSeams h) := by
  apply CountableLineCover.union
  · obtain ⟨q,r,hqr⟩ := all_mark_facetEdges_five_lines h OctadicPlacement.unit
    apply (CountableLineCover.iUnion (A := fun j => seamLine (q j) (r j))
      (fun j => CountableLineCover.line _ _)).mono
    intro x hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact hqr m ⟨x,hm,OctadicPlacement.unit_chart_apply x⟩
  · exact ((gridLines_lineCover _).image (graphAffine 0)).union
      (CountableLineCover.iUnion fun i : FacetIndex => (gridLines_lineCover _).image
        ((frameAffine (markedHeight h i) (OrientedFacetWindows.firstVertex i)).comp (graphAffine 0)))

private theorem exists_markedCell_of_window {z : Ambient 3} (hz : z ∈ horizontalPyramid) :
    ∃ i : FacetIndex, dropLast z ∈ markedCell i := by
  let x := dropLast z
  have hbox (j : Fin 2) : x.ofLp j ∈ Icc (-(1/2:ℝ)) (1/2) := by
    apply abs_le.mp
    have h := hz j
    change |z.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp j|) at h
    linarith only [h,abs_nonneg (z.ofLp 2)]
  let c := (Certificate.c:ℝ)
  by_cases hc : x.ofLp 0 ∈ Icc (-c) c ∧ x.ofLp 1 ∈ Icc (-c) c
  · obtain ⟨i,hi⟩ := exists_triangleCell x hc.1 hc.2
    exact ⟨.inl i,hi⟩
  · have ho : x.ofLp 0 ≤ -c ∨ c ≤ x.ofLp 0 ∨ x.ofLp 1 ≤ -c ∨ c ≤ x.ofLp 1 := by
      by_contra! hn
      exact hc ⟨⟨hn.1.le,hn.2.1.le⟩,hn.2.2.1.le,hn.2.2.2.le⟩
    obtain ⟨i,hi⟩ := exists_ringCell x (hbox 0) (hbox 1) ho
    exact ⟨.inr i,hi⟩

private theorem local_child_cover {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (w : Word (count (roundedNodeHeight t))) {z : Ambient 3}
    (hz : z ∈ horizontalPyramid)
    (hGraph : (profileAt p (positiveProfile B) w.length).height (dropLast z) = z.ofLp 2)
    (hn : z ∉ localSeams (roundedNodeHeight t)) :
    ∃ a : Label (count (roundedNodeHeight t)), allowed (roundedNodeHeight t) p w a ∧
      z ∈ ((mark (roundedNodeHeight t) a).placement (roundedNodeHeight t)).chart '' horizontalPyramid := by
  classical
  let h := roundedNodeHeight t
  by_cases hs : highLabel p w.length
  · obtain ⟨i,hi⟩ := exists_markedCell_of_window hz
    let x := dropLast z
    let f := markedHeight h i
    let v := OrientedFacetWindows.firstVertex i
    let e := OrientedFacetWindows.planarChart f v
    have hh : (positiveProfile B).height x = f x :=
      (roundedProfile_height t B.nonpos B.support x).trans
        (profileAffineHeight_eq_interpolant h (roundedNodeHeight_boundary t B.support)
          (i := .inl i) hi).symm
    rw [profileAt,ite_eq_left hs] at hGraph
    have hz' : graphLift f x = z := graphLift_eq_of_height (hGraph.symm.trans hh)
    have hInt : x ∈ interior (markedCell i) := by
      by_contra hnot
      apply hn
      apply Or.inl
      apply mem_iUnion.mpr
      refine ⟨.inr (i,unitSquare),x,?_,hz'⟩
      exact ⟨subset_closure hi,hnot⟩
    have hGrid : e.symm x ∉ gridLines 0 := by
      intro hg
      apply hn
      apply Or.inr
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨i,e.symm x,hg,?_⟩
      rw [AffineMap.comp_apply,frameAffine_apply,show (graphAffine 0 : Ambient 2 → Ambient 3) = planeEmbed from planeEmbed_affine,
        OrientedFacetWindows.frame_aligned]
      exact (congrArg (graphLift f) (e.apply_symm_apply x)).trans hz'
    obtain ⟨q,hq,hw⟩ := oriented_graph_cover h i hInt hGrid
    obtain ⟨a,ha⟩ := mark_exists h (m := .inr (i,q)) hq
    refine ⟨a, ?_,?_⟩
    · change ((mark h a).high ↔ highLabel p w.length)
      rw [ha]
      exact ⟨fun _ => hs, fun _ => trivial⟩
    · change z ∈ ((mark h a).placement h).chart '' horizontalPyramid
      rw [ha,Mark.placement,
        ← OrientedFacetWindows.window_eq_placement_image,← hz']
      exact hw
  · rw [profileAt,ite_eq_right hs,CapProfile.flat_height] at hGraph
    have hGrid : dropLast z ∉ gridLines flatVertex := by
      intro hg
      apply hn
      exact Or.inr (Or.inl ⟨dropLast z,hg,by
        rw [show (graphAffine 0 : Ambient 2 → Ambient 3) = planeEmbed from planeEmbed_affine]
        exact planeEmbed_dropLast_of_last_zero hGraph.symm⟩)
    obtain ⟨q,hq,hw⟩ := flat_graph_cover hz hGraph.symm hGrid
    obtain ⟨a,ha⟩ := mark_exists h (m := .inl q) hq
    refine ⟨a, ?_,?_⟩
    · change ((mark h a).high ↔ highLabel p w.length)
      rw [ha]
      exact ⟨False.elim, hs⟩
    · change z ∈ ((mark h a).placement h).chart '' horizontalPyramid
      rw [ha,Mark.placement]
      exact hw

/-- The part of a physical parent graph missed by every immediate child
is covered by countably many affine lines in the physical coordinates. -/
theorem uncovered_parentGraph_lineCover {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (w : (rules (roundedNodeHeight t) p).Address) :
    let R := rules (roundedNodeHeight t) p
    let L := layout (roundedNodeHeight t) p
    CountableLineCover {x | x ∈ (wordPlacement (roundedNodeHeight t) w.val).chart ''
      {z | z ∈ horizontalPyramid ∧
        (profileAt p (positiveProfile B) w.val.length).height (dropLast z) = z.ofLp 2} ∧
        ∀ a (ha : R.allowed w.val a), x ∉ L.window (R.extend w ha)} := by
  dsimp only
  let s := wordPlacement (roundedNodeHeight t) w.val
  apply ((localSeams_lineCover (roundedNodeHeight t)).image (chartAffine s)).mono
  rintro x ⟨⟨z,⟨hz,hG⟩,rfl⟩,havoid⟩
  refine ⟨z,?_ ,chartAffine_apply s z⟩
  by_contra hn
  obtain ⟨a,ha,hchild⟩ := local_child_cover B p w.val hz hG hn
  apply havoid a ha
  let R := rules (roundedNodeHeight t) p
  have ha' : R.allowed w.val a := ha
  change s.chart z ∈ (layout (roundedNodeHeight t) p).window (R.extend w ha')
  rw [(layout (roundedNodeHeight t) p).window_extend w ha',sitePlacement_eq_wordPlacement]
  exact ⟨z,hchild,rfl⟩

end ABG4.PhysicalMixedLayout
