module

public import ABG4.RellichR42FarEntropy

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarGreen ABG4.PhysicalEntropyFar ABG4.PhysicalLongLag ABG4.PhysicalEntropyNear
open Filter Harmonic MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The actual Green flux is at most 2^16 times the old flux.
The shorter Harnack chains therefore suffice for the prescribed
shell product budget using only the old flux squared. -/
theorem r42_shell_product_of_old_square_caps {σ : Measure Space} {S : Set Space} {b q : Space → ℝ}
    (j : ℕ) (hS : S ⊆ ball 0 (16^(j+1)))
    (hb : Measurable b) (hq : Measurable q) (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hbq : ∀ᵐ x ∂σ, b x ≤ 2^16*q x)
    (hCap : ∀ z ∈ S,
      let C := ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x ↦ (q x)^2) C σ ∧
      (∫ x in C, (q x)^2 ∂σ) ≤ (2:ℝ)^20*((2:ℝ)^(7553+1024*j))^2) :
    IntegrableOn (fun x ↦ b x*q x) S σ ∧ (∫ x in S, b x*q x ∂σ) ≤ productCap j := by
  obtain ⟨centers,hCount,hInside,hCover⟩ := shell_cap_cover 0 j hS
  let I := {z : Space // z ∈ centers}
  let C (i : I) := ball i.val ((1:ℝ)/2^12)
  let σC := Measure.sum (fun i : I ↦ σ.restrict (C i))
  let V : ℝ := (2:ℝ)^20*((2:ℝ)^(7553+1024*j))^2
  have hCover' : S ⊆ ⋃ i : I, C i := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hCover hx)
    obtain ⟨hz, hBall⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hBall⟩
  have hRel : σ.restrict S ≤ σC := (Measure.restrict_mono hCover' le_rfl).trans Measure.restrict_iUnion_le
  have hqSq (i : I) : IntegrableOn (fun x ↦ (q x)^2) (C i) σ ∧
      (∫ x in C i, (q x)^2 ∂σ) ≤ V := hCap i.val (hInside i.property)
  have hqInt : Integrable (fun x ↦ (q x)^2) σC :=
    integrable_sum_measure (fun i ↦ (hqSq i).1) (hasSum_fintype _).summable
  have hMajor : ∀ᵐ x ∂σC, 0 ≤ b x*q x ∧ b x*q x ≤ (2:ℝ)^16*(q x)^2 := by
    apply Measure.ae_sum_iff.2
    intro i
    apply ae_restrict_of_ae
    filter_upwards [hb0,hq0,hbq] with x hx hy hxy
    exact ⟨mul_nonneg hx hy, (mul_le_mul_of_nonneg_right hxy hy).trans_eq (by ring)⟩
  have hProd : Integrable (fun x ↦ b x*q x) σC := by
    apply (hqInt.const_mul ((2:ℝ)^16)).mono' (hb.mul hq).aestronglyMeasurable
    filter_upwards [hMajor] with x hx
    change ‖b x*q x‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  refine ⟨hProd.mono_measure hRel, ?_⟩
  have hCard : (Fintype.card I : ℝ) ≤ (2:ℝ)^(70+12*j) := by
    rw [Fintype.card_coe]
    exact_mod_cast hCount
  calc
    _ ≤ ∫ x, b x*q x ∂σC := integral_mono_measure hRel (hMajor.mono fun _ h ↦ h.1) hProd
    _ ≤ ∫ x, (2:ℝ)^16*(q x)^2 ∂σC :=
      integral_mono_ae hProd (hqInt.const_mul _) (hMajor.mono fun _ h ↦ h.2)
    _ = (2:ℝ)^16*(∑ i : I, ∫ x in C i, (q x)^2 ∂σ) := by
      rw [integral_const_mul, integral_sum_measure hqInt, tsum_fintype]
    _ ≤ (2:ℝ)^16*(∑ _i : I, V) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ (hqSq i).2) (by positivity)
    _ = (2:ℝ)^16*((Fintype.card I:ℝ)*V) := by simp
    _ ≤ (2:ℝ)^16*((2:ℝ)^(70+12*j)*V) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCard (by dsimp [V]; positivity)) (by positivity)
    _ ≤ productCap j := by
      dsimp [V, productCap]
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The signed far entropy from the old conormal square estimate
on each covering cap, using the same physical certificate. -/
theorem r42_actual_far_signed_entropy_of_old_squares_oriented
    {D E : Set Space} (hD : IsOpen D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hCone : ∀ R > 0, ShellCone D o R)
    {p : Space} (hp : p ∈ r42PostSiteDomain D o t ∩ ball 0 (1/2))
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    (f : R42FarFlux P.area
      ((harmonicMeasure (r42PostSiteDomain D o t) p).restrict P.region))
    (hDomination : ∀ᵐ x ∂P.area, f.green x ≤ 2^16*f.old x)
    {exceptional : Set Space} (hExceptional : MeasurableSet exceptional)
    (hArea : P.area exceptional < ⊤)
    (hFloor : ∀ᵐ x ∂P.area, x ∉ exceptional → lam⁻¹ ≤ f.old x)
    (hLocal : ∀ j z, z ∈ P.region ∩ radialShell 0 j →
      let C := ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x ↦ (f.old x)^2) C P.area ∧
      (∫ x in C, (f.old x)^2 ∂P.area) ≤ (2:ℝ)^20*((2:ℝ)^(7553+1024*j))^2) :
    Integrable (fun x ↦ fluxEntropy (f.new x)-fluxEntropy (f.old x)) P.area ∧
      (∫ x, fluxEntropy (f.new x)-fluxEntropy (f.old x) ∂P.area) ≤ (farCost:ℝ) := by
  let A := r42PostSiteDomain D o t
  let ν := harmonicMeasure A p
  let S (j : ℕ) := P.region ∩ radialShell 0 j
  have hA := r42PostSiteDomain_isOpen hD o t
  have hFin := r42_oldSite_ae_finiteExit o ht hLower
  let : IsProbabilityMeasure ν := firstExitLaw_isProbabilityMeasure hA _ (hFin _)
  have hGreen : P.area.withDensity (fun x ↦ ENNReal.ofReal (f.green x)) ≤ ν := by
    rw [f.green_density]
    exact Measure.restrict_le_self
  obtain ⟨hb,hMass⟩ := green_flux_integral_le_exit f.measurable_green.aestronglyMeasurable f.green_nonneg hGreen
  have hbOne : (∫ x, f.green x ∂P.area) ≤ 1 := by
    simpa only [setIntegral_univ, measureReal_def, measure_univ, ENNReal.toReal_one] using
      hMass univ MeasurableSet.univ
  have hTail := shell_mass_of_brownian_tail hA hFin hp
    (r42_actual_site_escape_step hD o ht hCone) f.measurable_green.aestronglyMeasurable f.green_nonneg hGreen
    P.measurable_region
  have hProd (j : ℕ) := r42_shell_product_of_old_square_caps j
    (show S j ⊆ ball 0 (16^(j+1)) from fun x hx ↦ by
      simpa only [mem_ball, PhysicalEntropyFar.shellRadius] using hx.2.2)
    f.measurable_green f.measurable_old f.green_nonneg f.old_nonneg hDomination (hLocal j)
  have hDisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j h ↦
    (radialShell_disjoint 0 h).mono inter_subset_right inter_subset_right
  have hK : (⋃ j, S j) = P.region := by
    apply subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro x hx
    have hFar : x ∈ ⋃ j, radialShell (0 : Space) j := by
      rw [iUnion_radialShell, mem_ofPred_eq, dist_zero_right]
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (by norm_num : (1/3:ℝ) ≤ 42/100).trans (P.patch_geometry i x hi).2.1.le
    obtain ⟨j,hj⟩ := mem_iUnion.mp hFar
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  have hRest : P.area.restrict P.region = P.area := by
    apply Measure.restrict_eq_self_of_ae_mem
    unfold R42FarAtlas.area
    apply Measure.ae_sum_iff.2
    intro i
    exact (ae_restrict_mem (P.measurable_patch i)).mono fun x hx ↦ mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨hLog,hLogBound⟩ := shell_log_moment_sum
    (fun j ↦ P.measurable_region.inter (measurable_radialShell 0 j)) hDisj
    hb f.measurable_old.aestronglyMeasurable f.green_nonneg f.old_nonneg hTail
    (fun j ↦ (hProd j).1) (fun j ↦ (hProd j).2)
  rw [hK] at hLog hLogBound
  rw [IntegrableOn, hRest] at hLog
  rw [hRest] at hLogBound
  exact far_correction f.measurable_old.aestronglyMeasurable f.measurable_new.aestronglyMeasurable
    hb f.green_nonneg f.old_nonneg (f.compare.mono fun _ h ↦ h.1)
    (f.compare.mono fun _ h ↦ h.2.1) (f.compare.mono fun _ h ↦ h.2.2)
    hbOne hLog hLogBound.le hExceptional hArea (inv_pos.mpr hlam) hFloor

#print axioms r42_shell_product_of_old_square_caps
/-- The axial specialization of the oriented estimate. -/
theorem r42_actual_far_signed_entropy_of_old_squares
    {D E : Set Space} (hD : IsOpen D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hCone : ∀ R > 0, ShellCone D o R)
    (hpD : pole (1/8) ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    (f : R42FarFlux P.area
      ((harmonicMeasure (r42PostSiteDomain D o t) (pole (1/8))).restrict P.region))
    (hDomination : ∀ᵐ x ∂P.area, f.green x ≤ 2^16*f.old x)
    {exceptional : Set Space} (hExceptional : MeasurableSet exceptional)
    (hArea : P.area exceptional < ⊤)
    (hFloor : ∀ᵐ x ∂P.area, x ∉ exceptional → lam⁻¹ ≤ f.old x)
    (hLocal : ∀ j z, z ∈ P.region ∩ radialShell 0 j →
      let C := ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x ↦ (f.old x)^2) C P.area ∧
      (∫ x in C, (f.old x)^2 ∂P.area) ≤ (2:ℝ)^20*((2:ℝ)^(7553+1024*j))^2) :
    Integrable (fun x ↦ fluxEntropy (f.new x)-fluxEntropy (f.old x)) P.area ∧
      (∫ x, fluxEntropy (f.new x)-fluxEntropy (f.old x) ∂P.area) ≤ (farCost:ℝ) := by
  have hp : pole (1/8) ∈ r42PostSiteDomain D o t ∩ ball 0 (1/2) := by
    refine ⟨hpD, ?_⟩
    rw [mem_ball, dist_zero_right, pole, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  exact r42_actual_far_signed_entropy_of_old_squares_oriented hD hLower o ht hlam hCone
    hp P f hDomination hExceptional hArea hFloor hLocal

#print axioms r42_actual_far_signed_entropy_of_old_squares

#print axioms r42_actual_far_signed_entropy_of_old_squares_oriented

end

end ABG4.Periodic
