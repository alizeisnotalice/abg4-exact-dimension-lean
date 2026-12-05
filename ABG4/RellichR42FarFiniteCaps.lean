module

public import ABG4.RellichR42FarCapRead

@[expose] public section
namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.PhysicalEntropyFar ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.RoundedGenerator
open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The shell cap estimates for the actual old finite-stage conormal,
at the current octadic width and for the inward local site normal. -/
theorem r42_finite_old_atlas_square_caps {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (n : ℕ) (o ν : Space) (ho : o ∈ frontier (stage B p n)) (hν : ‖ν‖ = 1) {lam : ℝ}
    (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x-o‖ ≤ (74/100:ℝ)*octadicScale (exponent v p n) →
      (x ∈ stage B p n ↔ 0 < plateHeight ν (x-o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B p n) (o+s • ν))
      lam (Ici 0) 0)
    {E : Set Space}
    (P : R42FarAtlas (r42PostSiteDomain (stage B p n) o (octadicScale (exponent v p n))) E)
    {f : Space → ℝ} (hf : Measurable f)
    (hSlope : ∀ i x, x ∈ P.patch i → HasDerivWithinAt
      (fun s : ℝ ↦ r42PostSitePotential (stage B p n) o (octadicScale (exponent v p n)) lam
        (x+s • affineFaceNormal (P.frame i))) (f x) (Ici 0) 0) :
    ∀ j z, z ∈ P.region ∩ radialShell 0 j →
      IntegrableOn (fun x ↦ (f x)^2) (ball z ((1:ℝ)/2^12)) P.area ∧
      (∫ x in ball z ((1:ℝ)/2^12), (f x)^2 ∂P.area) ≤ (2:ℝ)^20*((2:ℝ)^(7553+1024*j))^2 := by
  let D := stage B p n
  let t := octadicScale (exponent v p n)
  have ht : 0 < t := octadicScale_pos _
  obtain ⟨hD,hConn,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B p n
  obtain ⟨hCone,hScale,pick,hPick⟩ := r42_finite_stage_far_cap_geometry B p n
  have hData := r42_far_site_harmonic_data hD hConn hUpper hLower hCont o ht hlam
  intro j z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
  have hzFront := P.patch_frontier hData.isOpen hi
  obtain ⟨L,o',Q,O,hcenter,hO,hLip,hMark,hCap,hWindow,hGraph⟩ :=
    r42_actual_stage_old_cap_shape B p n o hzFront
  have hBound (y : Space) (hy : y ∈ closedBall z (1/512)) :
      r42PostSitePotential D o t lam y ≤ (2:ℝ)^(7553+1024*j) :=
    r42_oldSitePotential_far_cap_bound_sharp_oriented hD hConn hUpper hLower hCont hCone hScale
      pick hPick o ho ht hlam hν hOldGeometry hRight j hzFront hz.2 hy
  have hBound' (y : Space)
      (hy : y ∈ closedBall ((exitSimilarity o' (show 0 < (1/32:ℝ) by norm_num) L) r42FarCapCenter) (1/512)) :
      r42PostSitePotential D o t lam y ≤ (2:ℝ)^(7553+1024*j) :=
    hBound y (hcenter ▸ hy)
  have hResult := r42_far_atlas_cap_square P hData hf hSlope o' L Q hLip hMark
    (by positivity : 0 ≤ (2:ℝ)^(7553+1024*j)) hBound' hO hCap hWindow hGraph
  rw [hcenter] at hResult
  have hr : (1:ℝ)/4096 = 1/2^12 := by norm_num
  rwa [hr] at hResult

#print axioms r42_finite_old_atlas_square_caps

end

end ABG4.Periodic
