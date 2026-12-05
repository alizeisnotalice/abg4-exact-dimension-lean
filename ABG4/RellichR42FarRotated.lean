module

public import ABG4.RellichR42FarCapRead

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarFlux ABG4.PhysicalFarGreen ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian RealInnerProductSpace Topology

noncomputable section

theorem r42_rotation_brownianGreen3 (L : Space ≃ₗᵢ[ℝ] Space)
    {D : Set Space} (hD : IsOpen D) (p x : Space) :
    brownianGreen3 D p x = brownianGreen3 (L '' D) (L p) (L x) := by
  have hL := harmonicMeasure_map_affineSimilarity (0 : Space) (show (0:ℝ) < 1 by norm_num) L hD p
  simp only [one_smul,zero_add] at hL
  have hKernel (p' x' : Space) : newtonKernel3 (L p') (L x') = newtonKernel3 p' x' := by
    rw [newtonKernel3,newtonKernel3,L.isometry.dist_eq]
  unfold brownianGreen3 exitNewtonKernel3
  rw [hKernel, ← hL, lintegral_map]
  · simp_rw [hKernel]
  · exact (measurable_newtonKernel3.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  · exact L.continuous.measurable

theorem r42_rotation_finiteExit (L : Space ≃ₗᵢ[ℝ] Space)
    {D : Set Space} (hD : IsOpen D)
    (hFinite : ∀ x : Space, ∀ᵐ γ ∂euclideanWiener 3 x, exitTime D γ ≠ ⊤)
    (x : Space) : ∀ᵐ γ ∂euclideanWiener 3 x, exitTime (L ⁻¹' D) γ ≠ ⊤ := by
  let A := L ⁻¹' D
  have hA : IsOpen A := hD.preimage L.continuous
  have hL := harmonicMeasure_map_affineSimilarity (0 : Space) (show (0:ℝ) < 1 by norm_num) L hA x
  simp only [one_smul,zero_add,A,L.surjective.image_preimage] at hL
  let : IsProbabilityMeasure (harmonicMeasure D (L x)) :=
    firstExitLaw_isProbabilityMeasure hD _ (hFinite (L x))
  have hM : harmonicMeasure A x univ = 1 := by
    have hMap := congrArg (fun μ : Measure Space ↦ μ univ) hL
    rw [Measure.map_apply L.continuous.measurable MeasurableSet.univ, preimage_univ] at hMap
    exact hMap.trans (measure_univ (μ := harmonicMeasure D (L x)))
  rw [harmonicMeasure_apply_eq_exitEvent _ hA MeasurableSet.univ] at hM
  have hEvent : exitEvent A univ = {γ | exitTime A γ ≠ ⊤} := by ext γ; simp [exitEvent]
  apply ae_iff.2
  change euclideanWiener 3 x ({γ | exitTime A γ ≠ ⊤}ᶜ) = 0
  rw [← hEvent]
  rw [measure_compl (measurableSet_exitEvent hA MeasurableSet.univ) (by rw [hM]; exact ENNReal.one_ne_top),
    hM,measure_univ,tsub_self]

/-- Exterior comparison in the ambient axes, with the Brownian pole
rotated to the actual local site normal. The globally outward profiles
and their height estimates stay in the physical ambient axes. -/
theorem r42_actual_site_exterior_bulk_oriented
    {D E : Set Space} (hD : IsOpen D) (hConn : IsConnected D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (L : Space ≃ₗᵢ[ℝ] Space)
    (hTraceGeometry : ∀ x ∈ frontier D ∩ E,
      ‖x-o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight (L r42Normal) (x-o) = 0)
    (hOldGeometry : ∀ x, ‖x-o‖ ≤ (74/100:ℝ)*t →
      (x ∈ D ↔ 0 < plateHeight (L r42Normal) (x-o)))
    (hDepth : ∀ x ∈ E, ‖x-o‖ ≤ (39/100:ℝ)*t →
      -(2*(Certificate.eps:ℝ)*t) < plateHeight (L r42Normal) (x-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • L r42Normal))
      lam (Ici 0) 0)
    (hNorm : HasDerivAt (fun s : ℝ ↦ oddHalfBallData (plateReflection (pole 1))
      (plateHeight (pole 1)) (r42PostSitePotential D o t lam ∘ L) (s • pole 1)) 1 0)
    (hApproach : ∀ y ∈ frontier (L ⁻¹' r42PostSiteDomain D o t),
      HasExteriorNewtonApproach (L ⁻¹' r42PostSiteDomain D o t) y) :
    let A := r42PostSiteDomain D o t
    let U := r42PostSitePotential D o t lam
    let V := r42PostSitePotential E o t lam
    let G := brownianGreen3 A (L (pole (1/8)))
    let M := traceBound D E (t*lam)
    0 ≤ M ∧ M < 2^13*(Certificate.eps:ℝ) ∧
      ∀ x ∈ A, (42/100:ℝ) < ‖x‖ → U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x := by
  let A := r42PostSiteDomain D o t
  let A' := L ⁻¹' A
  let U := r42PostSitePotential D o t lam
  let V := r42PostSitePotential E o t lam
  let U' := U ∘ L
  let V' := V ∘ L
  let W' := V'-U'
  let M := traceBound D E (t*lam)
  let F := exitSimilarity o ht L
  have hA := r42PostSiteDomain_isOpen hD o t
  have hA' := hA.preimage L.continuous
  have hLowerD : ∀ y ∈ D, -H ≤ planarHeight y := fun _ hy ↦ hLower _ (hDE hy)
  have hν : ‖L r42Normal‖ = 1 := by rw [L.norm_map,r42Normal_norm]
  obtain ⟨hM0,hM,hInner,hInserted⟩ := traceBound_lt_two_pow_thirteen_eps_of_physical_site
    hD hE hDE hUpper hLower hContD hContE hGraft o (L r42Normal) hν ht hlam
    (by norm_num [Certificate.eps]) (by norm_num [Certificate.eps]) hTraceGeometry
    hOldGeometry hDepth hRight
  have hUData₀ := r42_far_site_harmonic_data hD hConn hUpper hLowerD hContD o ht hlam
  have hW0 (y : Space) : 0 ≤ W' y := by
    change 0 ≤ normalizedPotential E (t*lam) (F y) - normalizedPotential D (t*lam) (F y)
    by_cases hy : F y ∈ D
    · exact (hInner _ hy).1
    · rw [normalizedPotential_eq_zero_of_notMem hD _ hy,sub_zero]
      exact normalizedPotential_nonneg hE (hUpper.trans hDE) hLower (mul_pos ht hlam).le _
  have hWB (y : Space) : W' y ≤ M := by
    change normalizedPotential E (t*lam) (F y) - normalizedPotential D (t*lam) (F y) ≤ M
    by_cases hy : F y ∈ D
    · exact (hInner _ hy).2
    · rw [normalizedPotential_eq_zero_of_notMem hD _ hy,sub_zero]
      by_cases he : F y ∈ E
      · exact (hInserted _ ⟨he,hy⟩).2
      · rw [normalizedPotential_eq_zero_of_notMem hE _ he]
        exact hM0
  have hWZero (y : Space) (hy : y ∈ frontier A') (hr : (355/1000:ℝ) < ‖y‖) : W' y = 0 := by
    have hy' : F y ∈ frontier D := by
      change y ∈ F ⁻¹' frontier D
      rw [F.preimage_frontier]
      exact hy
    have hyD : F y ∉ D := fun h ↦ hy'.2 (hD.interior_eq.symm ▸ h)
    have hyE : F y ∉ E := by
      intro he
      have h := (hTraceGeometry (F y) ⟨hy',he⟩).1
      rw [exitSimilarity_apply,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,L.norm_map] at h
      exact hr.not_ge (le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) ht)
    change normalizedPotential E (t*lam) (F y)-normalizedPotential D (t*lam) (F y) = 0
    rw [normalizedPotential_eq_zero_of_notMem hE _ hyE,
      normalizedPotential_eq_zero_of_notMem hD _ hyD,sub_self]
  have hHeight (y : Space) : plateHeight (L r42Normal) (F y-o) = t*plateHeight (pole 1) y := by
    rw [exitSimilarity_apply,add_sub_cancel_left,map_smul,smul_eq_mul,plateHeight_apply,
      L.inner_map_map,← plateHeight_apply,r42Normal_eq_farPole]
  have hFlat (y : Space) (hy : y ∈ ball 0 (74/100)) :
      y ∈ A' ↔ 0 < plateHeight (pole 1) y := by
    have hr : ‖y‖ ≤ (74/100:ℝ) := (by simpa only [mem_ball,dist_zero_right] using hy :
      ‖y‖ < (74/100:ℝ)).le
    have hrF : ‖F y-o‖ ≤ (74/100:ℝ)*t := by
      rw [exitSimilarity_apply,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,L.norm_map,mul_comm]
      exact mul_le_mul_of_nonneg_right hr ht.le
    change F y ∈ D ↔ _
    rw [hOldGeometry _ hrF,hHeight,mul_pos_iff_of_pos_left ht]
  have he : (exitSimilarity 0 (show (0:ℝ) < 1 by norm_num) L : Space → Space) = L := by
    funext y
    simp [exitSimilarity_apply]
  obtain ⟨hU3,hUL⟩ : ContDiffOn ℝ 3 U' A' ∧ ∀ y ∈ A', (Δ U') y = 0 := by
    have h := r42_site_harmonic_data_comp_similarity hUData₀ 0 (show (0:ℝ) < 1 by norm_num) L
    rw [he] at h
    exact ⟨h.smooth,fun y hy ↦ (h.harmonic y hy).2.self_of_nhds⟩
  have hV3 : ContDiffOn ℝ 3 V' A' :=
    (r42PostSitePotential_contDiffOn_three hE (hUpper.trans hDE) hLower o t lam).comp
      L.contDiff.contDiffOn (fun _ hy ↦ hDE hy)
  have hVL (y : Space) (hy : y ∈ A') : (Δ V') y = 0 := by
    have h := r42_laplacian_comp_similarity 0 (show (0:ℝ) < 1 by norm_num) L V y
    simp only [he,one_pow,one_mul] at h
    rw [h]
    exact (r42PostSitePotential_harmonic hE (hUpper.trans hDE) hLower o ht.ne' lam _ (hDE hy)).2.self_of_nhds
  have hWL (y : Space) (hy : y ∈ A') : (Δ W') y = 0 := by
    change (Δ (V'-U')) y = 0
    rw [((hV3 y hy).contDiffAt (hA'.mem_nhds hy) |>.of_le (by norm_num)).laplacian_sub
      ((hU3 y hy).contDiffAt (hA'.mem_nhds hy) |>.of_le (by norm_num)),
      hVL _ hy, hUL _ hy,sub_self]
  have hUc : Continuous U' := (r42PostSitePotential_continuous hContD o t lam).comp L.continuous
  have hVc : Continuous V' := (r42PostSitePotential_continuous hContE o t lam).comp L.continuous
  have hU0 (y : Space) : 0 ≤ U' y := normalizedPotential_nonneg hD hUpper hLowerD (mul_pos ht hlam).le _
  have hUZ (y : Space) (hy : y ∉ A') : U' y = 0 := r42PostSitePotential_zero hD o t lam _ hy
  refine ⟨hM0,hM,fun x hx hxFar ↦ ?_⟩
  let y := L.symm x
  have hyA : y ∈ A' := by change L (L.symm x) ∈ A; rwa [L.apply_symm_apply]
  have hyR : (42/100:ℝ) < ‖y‖ := by dsimp [y]; rwa [L.symm.norm_map]
  have hBulk := exterior_bulk_inequalities_of_site hA' hFlat
    (r42_rotation_finiteExit L hA (r42_oldSite_ae_finiteExit o ht hLowerD)) hApproach
    hM0 hUc hU0 hUZ hU3 hUL hNorm (hVc.sub hUc) hW0 hWB (hV3.sub hU3) hWL hWZero hyA hyR
  rw [r42_rotation_brownianGreen3 L hA', L.surjective.image_preimage] at hBulk
  have hyv : L y = x := L.apply_symm_apply x
  change V (L y)-U (L y) ≤ _ ∧
    brownianGreen3 _ _ (L y) ≤ 2^16*U (L y) at hBulk
  rw [hyv] at hBulk
  exact ⟨sub_nonneg.mp (by simpa only [W',Pi.sub_apply, V', U', comp_apply, hyv] using hW0 y), hBulk⟩

#print axioms r42_rotation_brownianGreen3
#print axioms r42_rotation_finiteExit
#print axioms r42_actual_site_exterior_bulk_oriented

end

end ABG4.Periodic
