module

public import ABG4.PhysicalFiniteAgeCosts
public import ABG4.PhysicalGroupFluxLaw
public import ABG4.PhysicalGroupCoreMass

@[expose] public section
namespace ABG4.PhysicalFiniteGroupCharge
open Set Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry WidthAgeFlux PhysicalCoarseAge
  PhysicalRingBands PhysicalFiniteAgeCosts PhysicalGroupCoreMass RoundedGenerator
open scoped ENNReal

noncomputable abbrev groupPadding : Set (Ambient 2) := square (1/2+(Certificate.eta : ℝ))

/-- The projected group-start pieces of the finite-age proof. The deep
post-site observations are accounted for at their own exit stage. -/
noncomputable def finiteAgePreGroupSet (j : ℕ) : Set (Ambient 2) :=
  if j < 3 then groupPadding else
    (ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∪ ringOuterBand (Certificate.eta : ℝ)) ∪
      (if j < 56 then square (Certificate.c+(Certificate.eta:ℝ))
        else square (Certificate.c+(Certificate.eta:ℝ)) \
          square (Certificate.a-5*(Certificate.eta:ℝ)))

private theorem square_mono {a b : ℝ} (h : a ≤ b) : square a ⊆ square b :=
  fun _ hx i => (hx i).trans h

private theorem squarePad_nonneg : 0 ≤ (1/2+(Certificate.eta:ℝ)) := by norm_num [Certificate.eta]

theorem paddedGroupFlux_apply (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    {A : Set (Ambient 2)} (hA : MeasurableSet A) (hSub : A ⊆ groupPadding) :
    paddedGroupFlux ν s A = ENNReal.ofReal (s*(∫ x in A, groupDensity ν x)) := by
  have hFin : volume groupPadding ≠ ⊤ := by
    rw [groupPadding,volume_square squarePad_nonneg]
    exact ENNReal.ofReal_ne_top
  have hFinA : volume A ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono hSub)
  have hNorm : ∀ x ∈ A, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 :=
    fun x hx => square_norm_sq squarePad_nonneg (hSub hx)
  have hInt := (groupDensity_integrableOn ν hv hA hFinA hNorm).const_mul s
  have hNonneg : 0 ≤ᵐ[volume.restrict A] fun x => s*groupDensity ν x := by
    filter_upwards [ae_restrict_mem (μ := volume) hA] with x hx
    exact mul_nonneg hs (groupDensity_nonneg ν hv (hNorm x hx))
  rw [paddedGroupFlux,withDensity_apply _ hA,Measure.restrict_restrict_of_subset hSub,
    ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,integral_const_mul]

private theorem ringInnerBand_subset_padding (r : ℝ) : ringInnerBand r ⊆ groupPadding := by
  intro x hx
  obtain ⟨⟨r₀,b⟩,hc,_⟩ := mem_iUnion.mp hx
  obtain ⟨_,hp,hl,hu,_⟩ := hc
  apply square_mono (by norm_num [Certificate.eta] : (1/2:ℝ) ≤ 1/2+(Certificate.eta:ℝ))
  intro j
  apply abs_le.mpr
  fin_cases r₀ <;> fin_cases j <;> simp [ringP,ringQ,xCoord,yCoord] at hp hl hu ⊢ <;>
    constructor <;> linarith only [hp,hl,hu]

/-- The exterior ring charge can be applied to its intersection with
the padded old-plane test, which is the part seen by a successful path. -/
private theorem integral_ringOuterBand_inter_padding (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) :
    (∫ x in ringOuterBand (Certificate.eta : ℝ) ∩ groupPadding, groupDensity ν x) ≤
      6*(32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2) := by
  let S := ringOuterBand (Certificate.eta : ℝ) ∩ groupPadding
  have hS : MeasurableSet S := (measurableSet_ringOuterBand _).inter (measurableSet_square _)
  have hη : 0 ≤ (Certificate.eta : ℝ) := by norm_num [Certificate.eta]
  have hArea : volume S ≤ ENNReal.ofReal (32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2) :=
    (measure_mono inter_subset_left).trans (volume_ring_bands hη).2
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hArea
  have hNorm : ∀ x ∈ S, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 :=
    fun x hx => square_norm_sq squarePad_nonneg hx.2
  have hV := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rw [ENNReal.toReal_ofReal (by positivity)] at hV
  exact (groupDensity_outer_mass ν hv hS hFin hNorm).trans
    (mul_le_mul_of_nonneg_left hV (by norm_num))

/-- On the genuine group-start pieces, the reflected law pays the literal
short, collar, and ring coefficients. The early central square is charged
by its measured mass, even when the padding straddles the root aperture. -/
theorem finite_preGroup_projected_charge (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (μ : Measure (Ambient 2)) (hLaw : μ.restrict groupPadding ≤ paddedGroupFlux ν s)
    (hCore : μ (square (Certificate.d : ℝ)) ≤ ENNReal.ofReal m) (j : ℕ) :
    μ (finiteAgePreGroupSet j ∩ groupPadding) ≤ ENNReal.ofReal (groupAgeCost s m j) := by
  let r := 19*octadicScale j+(Certificate.eta : ℝ)
  let η := (Certificate.eta : ℝ)
  let I := ringInnerBand r
  let O := ringOuterBand η ∩ groupPadding
  let C := square (Certificate.c+(Certificate.eta:ℝ))
  have hη : 0 ≤ η := by norm_num [η,Certificate.eta]
  have hr : 0 ≤ r := add_nonneg (mul_nonneg (by norm_num) (octadicScale_pos _).le) hη
  have hC : C ⊆ groupPadding := square_mono
    (by norm_num [Certificate.c,Certificate.a,Certificate.w] :
      (Certificate.c : ℝ)+(Certificate.eta : ℝ) ≤ 1/2+(Certificate.eta:ℝ))
  have hDom {A : Set (Ambient 2)} (hA : MeasurableSet A) (hSub : A ⊆ groupPadding) :
      μ A ≤ paddedGroupFlux ν s A := by
    have h := hLaw A
    rwa [Measure.restrict_apply hA,inter_eq_left.mpr hSub] at h
  by_cases hj : j < 3
  · rw [finiteAgePreGroupSet,ite_eq_left hj,inter_self,groupAgeCost,ite_eq_left hj]
    exact (hDom (measurableSet_square _) subset_rfl).trans
      ((measure_mono (subset_univ _)).trans (by
        simpa only [mul_comm s] using paddedGroupFlux_full ν hv hs))
  have hI : μ I ≤ ENNReal.ofReal (s*((19/10)*(16*r))) := by
    have hsI := ringInnerBand_subset_padding r
    exact (hDom (measurableSet_ringInnerBand _) hsI).trans
      ((paddedGroupFlux_apply ν hv hs (measurableSet_ringInnerBand _) hsI).le.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (groupDensity_ring_bands_charge ν hv hr).1 hs)))
  have hO : μ O ≤ ENNReal.ofReal (s*(6*(32*η+96*η^2))) := by
    have hO := (measurableSet_ringOuterBand η).inter (measurableSet_square (1/2+η))
    exact (hDom hO inter_subset_right).trans
      ((paddedGroupFlux_apply ν hv hs hO inter_subset_right).le.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (integral_ringOuterBand_inter_padding ν hv) hs)))
  have hRing : μ I+μ O ≤ ENNReal.ofReal (s*ringAgeCost j) := by
    refine (add_le_add hI hO).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold ringAgeCost r η
    ring
  have hCollar {b : ℝ} (hb : 0 ≤ b) (hle : b ≤ (Certificate.c : ℝ)+η) :
      μ (C \ square b) ≤ ENNReal.ofReal
        (s*(24*(((Certificate.c : ℝ)+η)^2-b^2))) := by
    have hmA := (measurableSet_square ((Certificate.c : ℝ)+η)).diff (measurableSet_square b)
    have hSub : C \ square b ⊆ groupPadding := sdiff_subset.trans hC
    have hI := collar_group_mass ν hv hb hle
      (show (Certificate.c : ℝ)+η ≤ 1/2+η by norm_num [Certificate.c,Certificate.a,Certificate.w])
    exact (hDom hmA hSub).trans ((paddedGroupFlux_apply ν hv hs hmA hSub).le.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hI hs)))
  have openCost : 0 ≤ ringAgeCost j := by
    unfold ringAgeCost
    change 0 ≤ (19/10)*16*r+6*(32*η+96*η^2)
    positivity
  rw [finiteAgePreGroupSet,ite_eq_right hj,groupAgeCost,ite_eq_right hj]
  by_cases hJ : j < 56
  · rw [ite_eq_left hJ,ite_eq_left hJ]
    have hCsplit : C = square (Certificate.d : ℝ) ∪ (C \ square (Certificate.d : ℝ)) := by
      have hSmall : square (Certificate.d : ℝ) ⊆ C := square_mono
        (by norm_num [η,Certificate.d,Certificate.c,Certificate.a,Certificate.eta,Certificate.w])
      ext x
      have h (hx : x ∈ square (Certificate.d : ℝ)) := hSmall hx
      change x ∈ C ↔ x ∈ square (Certificate.d : ℝ) ∨ (x ∈ C ∧ x ∉ square (Certificate.d : ℝ))
      tauto
    have hh : (((I ∪ ringOuterBand η) ∪ C) ∩ groupPadding) ⊆ (I ∪ O) ∪ C := by
      intro x hx
      rcases hx.1 with (h|h)|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h,hx.2⟩)
      · exact Or.inr h
    have hL : μ C ≤ ENNReal.ofReal m + ENNReal.ofReal (s*(Certificate.earlyRim:ℝ)) := by
      rw [hCsplit]
      refine (measure_union_le _ _).trans (add_le_add hCore ?_)
      have he := hCollar (b := (Certificate.d:ℝ))
        (by norm_num [Certificate.d,Certificate.a,Certificate.w])
        (by norm_num [η,Certificate.d,Certificate.c,Certificate.a,Certificate.eta,Certificate.w])
      simpa only [η,Certificate.earlyRim,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,
        Rat.cast_ofNat] using he
    have hM : 0 ≤ (Certificate.earlyRim : ℝ) := by
      norm_num [Certificate.earlyRim,Certificate.c,Certificate.d,Certificate.a,Certificate.eta,Certificate.w]
    refine (measure_mono hh).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans hRing) hL).trans_eq ?_))
    rw [← ENNReal.ofReal_add hm (mul_nonneg hs hM),
      ← ENNReal.ofReal_add (mul_nonneg hs openCost) (add_nonneg hm (mul_nonneg hs hM))]
    congr 1
    ring
  · rw [ite_eq_right hJ,ite_eq_right hJ]
    let b := (Certificate.a : ℝ)-5*η
    have hh : (((I ∪ ringOuterBand η) ∪ (C \ square b)) ∩ groupPadding)
        ⊆ (I ∪ O) ∪ (C \ square b) := by
      intro x hx
      rcases hx.1 with (h|h)|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h,hx.2⟩)
      · exact Or.inr h
    have hL : μ (C \ square b) ≤ ENNReal.ofReal (s*(Certificate.deepRim:ℝ)) := by
      have he := hCollar (b := b) (by norm_num [b,η,Certificate.a,Certificate.eta])
        (by norm_num [b,η,Certificate.c,Certificate.a,Certificate.eta,Certificate.w])
      simpa only [b,η,Certificate.deepRim,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,
        Rat.cast_ofNat] using he
    have hM : 0 ≤ (Certificate.deepRim : ℝ) := by
      norm_num [Certificate.deepRim,Certificate.c,Certificate.a,Certificate.eta,Certificate.w]
    refine (measure_mono hh).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans hRing) hL).trans_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg hs openCost) (mul_nonneg hs hM)]
    congr 1
    ring

end ABG4.PhysicalFiniteGroupCharge
