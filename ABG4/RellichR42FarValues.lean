module

public import ABG4.RellichR42FarEscape

@[expose] public section
namespace ABG4.Periodic

open Filter Harmonic InnerProductSpace Metric Set
open ABG4.PhysicalCarleson ABG4.PhysicalEntropyFar ABG4.PhysicalFarGreen
open ABG4.PhysicalLongLag ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel
open scoped ContDiff Laplacian RealInnerProductSpace Topology

noncomputable section

private theorem r42Value_normal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

/-- The center-scale comparison uses the actual normalized old
profile and its right derivative in the pre-site domain. -/
theorem r42_normalized_old_small_value_oriented
    {D : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    {ν : Space} (hν : ‖ν‖ = 1)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight ν (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • ν))
      lam (Ici 0) 0)
    {y : Space} (hy : ‖y - o‖ ≤ t/8) :
    normalizedPotential D (t*lam) y ≤ 2 := by
  let z : Space := t⁻¹ • (y-o)
  have hz : o+t • z = y := by
    dsimp [z]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  have hNorm : ‖z‖ ≤ (1:ℝ)/8 := by
    dsimp [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul]
    apply (div_le_iff₀ ht).2
    linarith only [hy]
  let u := oldSiteProfile D o t (t*lam)
  have hU : normalizedPotential D (t*lam) y = u z := by
    dsimp [u]
    rw [oldSiteProfile_eq_of_norm_le (hNorm.trans (by norm_num)), hz]
  by_cases hyD : y ∈ D
  · have hzPos : 0 < plateHeight ν z := by
      have h': ‖y - o‖ ≤ (74/100:ℝ)*t := hy.trans (by linarith)
      have h := (hOldGeometry y h').1 hyD
      dsimp [z]
      rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr ht) h
    obtain ⟨hu, hu₀, hZero, hC, hLap⟩ :=
      oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
    have hDerivative := oldSiteProfile_normalizes_of_rightDerivative hν
      ht hlam hRight hu hu₀ hZero hC hLap
    have hRatio : ‖z‖/(74/100:ℝ) ≤ 1/4 := by
      apply (div_le_iff₀ (by norm_num)).2
      linarith only [hNorm]
    have hVal := (halfBallProfile_div_height_bounds (by norm_num) hν
      hu hu₀ hZero hC hLap hDerivative hRatio (by norm_num) hzPos).2
    have hHeight : plateHeight ν z ≤ 1/8 := by
      rw [plateHeight_apply]
      exact (real_inner_le_norm _ _).trans (by rw [hν, mul_one]; exact hNorm)
    rw [hU]
    exact ((div_le_iff₀ hzPos).1 hVal).trans
      ((mul_le_mul_of_nonneg_left hHeight (by norm_num)).trans (by norm_num))
  · rw [normalizedPotential_eq_zero_of_notMem hD _ hyD]
    norm_num

private theorem r42_site_frontier_physical {D : Set Space} (o : Space) {t : ℝ} (ht : t ≠ 0)
    {z : Space} (hz : z ∈ frontier (r42PostSiteDomain D o t)) : o+t • z ∈ frontier D := by
  let A : Space ≃ₜ Space := (Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addLeft o)
  change z ∈ A ⁻¹' frontier D
  rw [A.preimage_frontier]
  exact hz

private theorem r42_far_pow_up (t : ℝ) (j : ℕ) :
    (t/512)*(2:ℝ)^(4*j+17) = t*16^(j+2) := by
  rw [show (16:ℝ)^(j+2) = (2:ℝ)^(4*j+8) by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul]; congr 1,
    show 4*j+17 = (4*j+8)+9 by omega, pow_add]
  norm_num
  ring

private theorem r42_far_pow_down (t : ℝ) (j : ℕ) :
    (t/8)*(2:ℝ)^(4*j+11) = t*16^(j+2) := by
  rw [show (16:ℝ)^(j+2) = (2:ℝ)^(4*j+8) by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul]; congr 1,
    show 4*j+11 = (4*j+8)+3 by omega, pow_add]
  norm_num
  ring

/-- The actual normalized old potential is bounded on the enlarged
far-shell cap. Two dyadic corkscrew chains use (8j+29) comparisons
in total, with the remaining constants absorbed by the published cap. -/
theorem r42_oldSitePotential_far_cap_bound_sharp_oriented
    {D : Set Space} (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Space → ℝ → Space)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Space) (ho : o ∈ frontier D) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    {ν : Space} (hν : ‖ν‖ = 1)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight ν (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • ν))
      lam (Ici 0) 0)
    (j : ℕ) {z y : Space} (hz : z ∈ frontier (r42PostSiteDomain D o t))
    (hShell : z ∈ radialShell 0 j) (hy : y ∈ closedBall z (1/512)) :
    r42PostSitePotential D o t lam y ≤ (2:ℝ)^(7553+1024*j) := by
  let Z := o+t • z
  let s := t/512
  let b := t/8
  let R := t*(16:ℝ)^(j+2)
  let K : ℝ := 2^128
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let u := planarFluxPotential D
  have hDc : Dᶜ.Nonempty := ⟨o, fun h ↦ ho.2 (hD.interior_eq.symm ▸ h)⟩
  have hZ := r42_site_frontier_physical o ht.ne' hz
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hZrad : dist Z o ≤ R := by
    change dist (o+t • z) o ≤ R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hB : ‖z‖ < (16:ℝ)^(j+1) := by
      simpa only [dist_zero_right, PhysicalEntropyFar.shellRadius] using hShell.2
    exact mul_le_mul_of_nonneg_left
      (hB.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) ht.le
  have hY : o+t • y ∈ closedBall Z s := by
    rw [mem_closedBall, dist_eq_norm, show o+t • y-Z = t • (y-z) by dsimp [Z]; rw [add_sub_add_left_eq_sub, smul_sub],
      norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) ht.le).trans_eq (by dsimp [s]; ring)
  have hCarleson := physical_carleson_of_comparable_scale hD hDc hUpper hLower hCont hCone
    hScale choose hChoose Z hZ hs
    (planarFluxPotential_pos hD hConn hUpper hLower (hChoose Z hZ s hs).1) _ hY
  have hUp := corkscrew_dyadic_compare hScale choose hChoose Z hZ hs (4*j+17)
  rw [show s*2^(4*j+17) = R from r42_far_pow_up t j] at hUp
  have hDown := corkscrew_dyadic_compare_reverse hScale choose hChoose o ho hb (4*j+11)
  rw [show b*2^(4*j+11) = R from r42_far_pow_down t j] at hDown
  have hCompare :=
    hScale o ho R hR (choose Z R) ⟨(hChoose Z hZ R hR).1, mem_closedBall.mpr
      ((dist_triangle _ Z o).trans (by linarith only [(hChoose Z hZ R hR).2.1, hZrad, hR]))⟩
      (choose o R) ⟨(hChoose o ho R hR).1,
        mem_closedBall.mpr ((hChoose o ho R hR).2.1.trans (by linarith))⟩
      (hChoose Z hZ R hR).2.2 (hChoose o ho R hR).2.2
  have hAnchor : u (choose o b) ≤ 2*(t*lam) := by
    apply (div_le_iff₀ (mul_pos ht hlam)).1
    exact r42_normalized_old_small_value_oriented hD hUpper hLower hCont o ht hlam hν hOldGeometry hRight
      (by rw [← dist_eq_norm]; exact (hChoose o ho b hb).2.1.trans (by dsimp [b]; linarith))
  have hCombined : u (o+t • y) ≤ (2:ℝ)^3840*K^(8*j+29)*(2*(t*lam)) := calc
    _ ≤ (2:ℝ)^3840*u (choose Z s) := hCarleson
    _ ≤ (2:ℝ)^3840*(K^(4*j+17)*u (choose Z R)) :=
      mul_le_mul_of_nonneg_left hUp (by positivity)
    _ ≤ (2:ℝ)^3840*(K^(4*j+17)*(K*u (choose o R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCompare (pow_nonneg hK _)) (by positivity)
    _ ≤ (2:ℝ)^3840*(K^(4*j+17)*(K*(K^(4*j+11)*(2*(t*lam))))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hDown.trans (mul_le_mul_of_nonneg_left hAnchor
          (pow_nonneg hK _))) hK) (pow_nonneg hK _)) (by positivity)
    _ = _ := by
      rw [← mul_assoc K, ← mul_assoc (K^(4*j+17)), ← mul_assoc (K^(4*j+17)),
        ← pow_succ, ← pow_add, show 4*j+17+1+(4*j+11) = 8*j+29 by omega]
      ring
  apply (div_le_iff₀ (mul_pos ht hlam)).2
  refine hCombined.trans ?_

  have hPow : (2:ℝ)^3840*K^(8*j+29)*2 = (2:ℝ)^(7553+1024*j) := by
    rw [show K = (2:ℝ)^128 from rfl, ← pow_mul, ← pow_add, ← pow_succ]
    exact congrArg (fun n : ℕ ↦ (2:ℝ)^n)
      (show 3840+128*(8*j+29)+1 = 7553+1024*j by omega)
  rw [← hPow]
  exact le_of_eq (by ring)

theorem r42_oldSitePotential_far_cap_bound_oriented
    {D : Set Space} (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Space → ℝ → Space)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Space) (ho : o ∈ frontier D) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    {ν : Space} (hν : ‖ν‖ = 1)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight ν (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • ν))
      lam (Ici 0) 0)
    (j : ℕ) {z y : Space} (hz : z ∈ frontier (r42PostSiteDomain D o t))
    (hShell : z ∈ radialShell 0 j) (hy : y ∈ closedBall z (1/512)) :
    r42PostSitePotential D o t lam y ≤ oldValueCap j := by
  apply (r42_oldSitePotential_far_cap_bound_sharp_oriented hD hConn hUpper hLower hCont hCone
    hScale choose hChoose o ho ht hlam hν hOldGeometry hRight j hz hShell hy).trans
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The axial specialization of the oriented estimate. -/
theorem r42_normalized_old_small_value
    {D : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {y : Space} (hy : ‖y - o‖ ≤ t/8) :
    normalizedPotential D (t*lam) y ≤ 2 := by
  exact r42_normalized_old_small_value_oriented hD hUpper hLower hCont o ht hlam
    r42Value_normal_norm hOldGeometry hRight hy

/-- The axial specialization of the oriented estimate. -/
theorem r42_oldSitePotential_far_cap_bound_sharp
    {D : Set Space} (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Space → ℝ → Space)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Space) (ho : o ∈ frontier D) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    (j : ℕ) {z y : Space} (hz : z ∈ frontier (r42PostSiteDomain D o t))
    (hShell : z ∈ radialShell 0 j) (hy : y ∈ closedBall z (1/512)) :
    r42PostSitePotential D o t lam y ≤ (2:ℝ)^(7553+1024*j) := by
  exact r42_oldSitePotential_far_cap_bound_sharp_oriented hD hConn hUpper hLower hCont
    hCone hScale choose hChoose o ho ht hlam r42Value_normal_norm hOldGeometry hRight j hz hShell hy

/-- The axial specialization of the oriented estimate. -/
theorem r42_oldSitePotential_far_cap_bound
    {D : Set Space} (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (hCone : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → ShellCone D x r)
    (hScale : ComparableScaleBound D) (choose : Space → ℝ → Space)
    (hChoose : ∀ z ∈ frontier D, ∀ s : ℝ, 0 < s → InteriorPointAtScale D z s (choose z s))
    (o : Space) (ho : o ∈ frontier D) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    (j : ℕ) {z y : Space} (hz : z ∈ frontier (r42PostSiteDomain D o t))
    (hShell : z ∈ radialShell 0 j) (hy : y ∈ closedBall z (1/512)) :
    r42PostSitePotential D o t lam y ≤ oldValueCap j := by
  exact r42_oldSitePotential_far_cap_bound_oriented hD hConn hUpper hLower hCont
    hCone hScale choose hChoose o ho ht hlam r42Value_normal_norm hOldGeometry hRight j hz hShell hy

#print axioms r42_normalized_old_small_value
#print axioms r42_oldSitePotential_far_cap_bound_sharp
#print axioms r42_oldSitePotential_far_cap_bound

#print axioms r42_normalized_old_small_value_oriented
#print axioms r42_oldSitePotential_far_cap_bound_sharp_oriented
#print axioms r42_oldSitePotential_far_cap_bound_oriented

end

end ABG4.Periodic
