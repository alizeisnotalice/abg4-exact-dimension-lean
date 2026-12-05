module

public import ABG4.RellichR42RimTrace
public import ABG4.MixedHighStageNormalBound

@[expose] public section

namespace ABG4.Periodic

open Harmonic InnerProductSpace MeasureTheory Metric PhysicalPotentialCorrection ReflectedKernel Set
open TaperedGenerator
open scoped ContDiff RealInnerProductSpace

noncomputable section

private theorem r42LocalHeight (y : Space) : plateHeight r42Normal y = y 2 := by
  rw [plateHeight_apply, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private theorem r42LocalNormal : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem r42_profile_zero_of_outer {T : Phase → ℝ} (d : PeriodicGraphData T)
    {x : Ambient 2} (hx : ∃ i : Fin 2, (Certificate.c:ℝ) ≤ |x i|) :
    (profile d).height x = 0 := by
  apply RoundedGenerator.roundedProfile_height_outer
  obtain ⟨i,hi⟩ := hx
  fin_cases i
  · rcases le_abs'.mp hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases le_abs'.mp hi with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Outside the widened plateau, a fixed radius unit ball sees only a flat
post-site boundary. This uses the literal rounded support radius. -/
theorem r42_near_outer_halfBall {E : Set Space} {o : Space} {t : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {z : Space} (hZ : ‖z‖ ≤ 42/100) (hZ₀ : z 2 = 0)
    (hOut : ∃ i : Fin 2, 51/200 ≤ |(r42Horizontal z) i|)
    {y : Space} (hy : y ∈ ball z (1/1024:ℝ)) :
    y ∈ r42PostSiteDomain E o t ↔ 0 < plateHeight r42Normal (y-z) := by
  have hdist := mem_ball.mp hy
  have hN : y ∈ ball 0 (469/1000:ℝ) := by
    rw [mem_ball,dist_zero_right]
    have h := norm_le_insert' y z
    rw [← dist_eq_norm] at h
    linarith only [h,hdist,hZ]
  have hχ : (profile d).height (r42Horizontal y) = 0 := by
    obtain ⟨i,hi⟩ := hOut
    have hCoord : |(r42Horizontal z) i - (r42Horizontal y) i| ≤ dist y z := by
      calc
        _ = ‖(r42Horizontal (z-y)) i‖ := by rw [map_sub, Real.norm_eq_abs]; rfl
        _ ≤ ‖r42Horizontal (z-y)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖z-y‖ := r42Horizontal_norm_le _
        _ = _ := by rw [← dist_eq_norm,dist_comm]
    have hAbs := abs_sub_abs_le_abs_sub ((r42Horizontal z) i) ((r42Horizontal y) i)
    have hSmall : (Certificate.c : ℝ) < 51/200-1/1024 := by
      norm_num [Certificate.c,Certificate.a,Certificate.w]
    exact r42_profile_zero_of_outer d ⟨i, by linarith only [hCoord,hAbs,hi,hSmall,hdist]⟩
  rw [hGraph y hN,hχ,r42LocalHeight]
  change 0 < y 2 ↔ 0 < y 2 - z 2
  rw [hZ₀,sub_zero]

/-- The old normalization and the actual correction comparison bound the
post-site potential on the full ball used for near outer patches. -/
theorem r42_actual_post_near_value_le
    {D E : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ y ∈ frontier D ∩ E,
      ‖y-o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (y-o) = 0)
    (hOldGeometry : ∀ y, ‖y-o‖ ≤ (74/100:ℝ)*t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y-o)))
    (hDepth : ∀ y ∈ E, ‖y-o‖ ≤ (39/100:ℝ)*t → -(2*epsilon*t) < plateHeight r42Normal (y-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0) {y : Space} (hy : ‖y‖ ≤ 47/100) :
    r42PostSitePotential E o t lam y ≤ 257 := by
  have hs : 0 < t*lam := mul_pos ht hlam
  obtain ⟨_,hM,hInner,hNew⟩ := traceBound_lt_two_pow_thirteen_eps_of_physical_site hD hE hDE hUpper
    hLower hContD hContE hGraft o r42Normal r42LocalNormal ht hlam epsilon_pos
    (by norm_num [epsilon,Certificate.eps]) hTraceGeometry hOldGeometry hDepth hRight
  let x := o+t • y
  by_cases hx : x ∈ D
  · have hxNorm : ‖x-o‖ ≤ (74/100:ℝ)*t := by
      rw [show x-o=t • y by simp [x],norm_smul,Real.norm_of_nonneg ht.le,mul_comm t]
      exact mul_le_mul_of_nonneg_right (hy.trans (by norm_num)) ht.le
    have hh : 0 < plateHeight r42Normal y := by
      have h := (hOldGeometry x hxNorm).mp hx
      rw [show x-o=t • y by simp [x], map_smul, smul_eq_mul] at h
      exact (mul_pos_iff_of_pos_left ht).mp h
    obtain ⟨hu,hu0,hZero,hC,hLap⟩ := oldSiteProfile_flat_data hD hUpper
      (fun p hp ↦ hLower p (hDE hp)) hContD ht hs hOldGeometry
    have hN := oldSiteProfile_normalizes_of_rightDerivative r42LocalNormal ht hlam hRight
      hu hu0 hZero hC hLap
    have hB := (halfBallProfile_div_height_bounds (by norm_num) r42LocalNormal
      hu hu0 hZero hC hLap hN
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 74/100)).2
        (hy.trans_eq (by norm_num : (47:ℝ)/100 = 47/74*(74/100)))) (by norm_num) hh).2
    have hU : normalizedPotential D (t*lam) x ≤ 256 := by
      have hV := (div_le_iff₀ hh).mp (hB.trans (by norm_num : (1+(47:ℝ)/74)/(1-47/74)^4 ≤ 256))
      rw [oldSiteProfile_eq_of_norm_le (hy.trans (by norm_num : (47:ℝ)/100 ≤ 74/100))] at hV
      have hH : plateHeight r42Normal y ≤ 1 := by
        rw [r42LocalHeight]
        exact (le_abs_self _).trans ((PiLp.norm_apply_le y (2 : Fin 3)).trans (hy.trans (by norm_num)))
      linarith only [hH,hV]
    change normalizedPotential E (t*lam) x ≤ 257
    have h := (hInner x hx).2
    have hSmall : (2:ℝ)^13*epsilon ≤ 1 := by norm_num [epsilon,Certificate.eps]
    linarith only [h,hM,hU,hSmall]
  · by_cases hE' : x ∈ E
    · have h := (hNew x ⟨hE',hx⟩).2
      change normalizedPotential E (t*lam) x ≤ 257
      have hSmall : (2:ℝ)^13*epsilon ≤ 1 := by norm_num [epsilon,Certificate.eps]
      linarith only [h,hM,hSmall]
    · rw [r42PostSitePotential_zero hE o t lam y hE']
      norm_num

/-- The normalized flux on the uncovered flat part of the near frontier is
at most 2^22, by reflection on a literal unit-radius 1/1024 chart. -/
theorem r42_actual_near_outer_normal_le
    {E : Set Space} {o : Space} {t lam H : ℝ}
    (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    (hBound : ∀ y : Space, ‖y‖ ≤ 47/100 → r42PostSitePotential E o t lam y ≤ 257)
    {z : Space} (hZ : ‖z‖ ≤ 42/100) (hZ₀ : z 2 = 0)
    (hOut : ∃ i : Fin 2, 51/200 ≤ |(r42Horizontal z) i|)
    {g : Space → ℝ} (hg : DifferentiableAt ℝ g (r42SiteDilation o t z))
    (hAgree : EqOn g (planarFluxPotential E)
      (closedBall (r42SiteDilation o t z) (t/4096) ∩
        {y | 0 ≤ plateHeight r42Normal (y-r42SiteDilation o t z)})) :
    fderiv ℝ g (r42SiteDilation o t z) r42Normal / lam ≤ (2:ℝ)^22 := by
  let c := r42SiteDilation o t z
  let R := t/1024
  let K := (257:ℝ)*(t*lam)
  let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.refl ℝ Space
  have hn : affineFaceNormal L = r42Normal := rfl
  have htScale : 0 < t*lam := mul_pos ht hlam
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBack (y : Space) :
      let v := t⁻¹ • (y-o)
      r42SiteDilation o t v = y ∧ y-c = t • (v-z) := by
    intro v
    have he : t • v = y-o := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ ht.ne',one_smul]
    exact ⟨by rw [r42SiteDilation,he]; abel, by rw [smul_sub,he]; unfold c r42SiteDilation; abel⟩
  have hHalf (y : Space) (hy : y ∈ ball c R) :
      y ∈ E ↔ 0 < ⟪y-c,affineFaceNormal L⟫_ℝ := by
    let v := t⁻¹ • (y-o)
    have h := hBack y
    have hv : v ∈ ball z (1/1024:ℝ) := by
      rw [mem_ball,dist_eq_norm]
      have hh := mem_ball.mp hy
      rw [dist_eq_norm,h.2,norm_smul,Real.norm_of_nonneg ht.le] at hh
      change t * ‖v-z‖ < t / 1024 at hh
      apply (mul_lt_mul_iff_right₀ ht).mp
      convert hh using 1 <;> ring
    have hh := r42_near_outer_halfBall d hGraph hZ hZ₀ hOut hv
    rw [hn, ← plateHeight_apply, h.2, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left ht]
    change y ∈ E ↔ _
    rwa [show y ∈ E ↔ v ∈ r42PostSiteDomain E o t from by
      change y ∈ E ↔ r42SiteDilation o t v ∈ E
      rw [h.1]]
  have hValue (y : Space) (hy : y ∈ closedBall c (R/2)) : planarFluxPotential E y ≤ K := by
    let v := t⁻¹ • (y-o)
    have h := hBack y
    have hv : dist v z ≤ (1/2048:ℝ) := by
      rw [dist_eq_norm]
      have hh := mem_closedBall.mp hy
      rw [dist_eq_norm,h.2,norm_smul,Real.norm_of_nonneg ht.le] at hh
      exact (mul_le_mul_iff_right₀ ht).mp (by convert hh using 1 <;> dsimp [R] <;> ring)
    have hVnorm : ‖v‖ ≤ 47/100 := by
      have he := norm_le_insert' v z
      rw [← dist_eq_norm] at he
      linarith only [he,hv,hZ]
    have hw := (div_le_iff₀ htScale).mp (hBound v hVnorm)
    change planarFluxPotential E (r42SiteDilation o t v) ≤ K at hw
    rwa [h.1] at hw
  have h := MixedHighStageNormalBound.actual_affine_normal_derivative_le hE hUpper hLower
    hContE hR hK L hHalf hValue hg (by
      rw [hn]
      simp_rw [plateHeight_apply] at hAgree
      convert hAgree using 1
      have hRadius : R/4 = t/4096 := by dsimp [R]; ring
      rw [hRadius])
  rw [hn] at h
  apply (div_le_iff₀ hlam).mpr
  refine h.trans ?_
  dsimp [K,R]
  rw [div_le_iff₀ (div_pos ht (by norm_num))]
  have hpos : 0 ≤ t*lam := htScale.le
  nlinarith only [hpos]

end

end ABG4.Periodic
