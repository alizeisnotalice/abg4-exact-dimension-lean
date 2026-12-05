module

public import ABG4.RellichR42FarFiniteCaps
public import ABG4.RellichR42FarRotated
public import ABG4.RellichR42FarDominated

@[expose] public section
namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.PhysicalFarGreen ABG4.PhysicalEntropyNear
open ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.RoundedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

theorem r42_rotated_pole_mem_of_oldGeometry {D : Set Space} (o : Space) {t : ℝ}
    (ht : 0 < t) (L : Space ≃ₗᵢ[ℝ] Space)
    (hOldGeometry : ∀ x, ‖x-o‖ ≤ (74/100:ℝ)*t →
      (x ∈ D ↔ 0 < plateHeight (L r42Normal) (x-o))) :
    L (pole (1/8)) ∈ r42PostSiteDomain D o t ∩ ball 0 (1/2) := by
  have hp : pole (1/8) = (1/8:ℝ) • r42Normal := by
    rw [r42Normal_eq_farPole]
    ext i
    change PiLp.single 2 (β := fun _ : Fin 3 ↦ ℝ) (2:Fin 3) (1/8:ℝ) i =
      (1/8:ℝ)*PiLp.single 2 (β := fun _ : Fin 3 ↦ ℝ) (2:Fin 3) (1:ℝ) i
    by_cases h : i = 2
    · subst i
      rw [PiLp.single_eq_same,PiLp.single_eq_same,mul_one]
    · rw [PiLp.single_eq_of_ne _ h,PiLp.single_eq_of_ne _ h,mul_zero]
  have hn : ‖L r42Normal‖ = 1 := by rw [L.norm_map,r42Normal_norm]
  have hpn : ‖L (pole (1/8))‖ = (1/8:ℝ) := by
    rw [hp,map_smul,norm_smul,Real.norm_eq_abs,hn]
    norm_num
  refine ⟨?_, by rw [mem_ball,dist_zero_right,hpn]; norm_num⟩
  change o+t • L (pole (1/8)) ∈ D
  have hNear : ‖o+t • L (pole (1/8))-o‖ ≤ (74/100:ℝ)*t := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hpn]
    linarith only [ht]
  apply (hOldGeometry _ hNear).2
  rw [add_sub_cancel_left,hp,L.map_smul,smul_smul,map_smul,smul_eq_mul,plateHeight_apply]
  have h : inner ℝ (L r42Normal) (L r42Normal) = 1 := by
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
  rw [h]
  positivity

/-- The far entropy estimate for the actual finite successive potentials.
All flux and square estimates follow from the local old half-ball and the
trace and depth geometry of the inserted graft. -/
theorem r42_finite_stage_far_entropy_of_geometry {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (n : ℕ) (o : Space) (L : Space ≃ₗᵢ[ℝ] Space) {lam : ℝ} (hlam : 0 < lam)
    (ho : o ∈ frontier (stage B p n))
    (hDE : stage B p n ⊆ stage B p (n+1))
    (hGraft : Bornology.IsBounded (stage B p (n+1) \ stage B p n))
    (hTrace : ∀ x ∈ frontier (stage B p n) ∩ stage B p (n+1),
      ‖x-o‖ ≤ (355/1000:ℝ)*octadicScale (exponent v p n) ∧
      plateHeight (L r42Normal) (x-o) = 0)
    (hOld : ∀ x, ‖x-o‖ ≤ (74/100:ℝ)*octadicScale (exponent v p n) →
      (x ∈ stage B p n ↔ 0 < plateHeight (L r42Normal) (x-o)))
    (hDepth : ∀ x ∈ stage B p (n+1), ‖x-o‖ ≤ (39/100:ℝ)*octadicScale (exponent v p n) →
      -(2*(Certificate.eps:ℝ)*octadicScale (exponent v p n)) < plateHeight (L r42Normal) (x-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B p n) (o+s • L r42Normal))
      lam (Ici 0) 0)
    (hNorm : HasDerivAt (fun s : ℝ ↦ oddHalfBallData (plateReflection (pole 1)) (plateHeight (pole 1))
      (r42PostSitePotential (stage B p n) o (octadicScale (exponent v p n)) lam ∘ L) (s • pole 1)) 1 0)
    (P : R42FarAtlas (r42PostSiteDomain (stage B p n) o (octadicScale (exponent v p n)))
      (r42PostSiteDomain (stage B p (n+1)) o (octadicScale (exponent v p n))))
    (hpAway : ∀ i, L (pole (1/8)) ∉ ball (P.center i) (P.radius i))
    {K : Set Space} (hK : MeasurableSet K) (hArea : P.area K < ⊤)
    (hOuter : ∀ i x, x ∈ P.patch i → x ∉ K →
      affineFaceNormal (P.frame i) = r42Normal ∧
      planarHeight (o+octadicScale (exponent v p n) • x) = 0) :
    let D := stage B p n
    let E := stage B p (n+1)
    let t := octadicScale (exponent v p n)
    let U := r42PostSitePotential D o t lam
    let V := r42PostSitePotential E o t lam
    ∃ f : R42FarFlux P.area ((harmonicMeasure (r42PostSiteDomain D o t) (L (pole (1/8)))).restrict P.region),
      (∀ i x, x ∈ P.patch i →
        HasDerivWithinAt (fun s : ℝ ↦ U (x+s • affineFaceNormal (P.frame i))) (f.old x) (Ici 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ V (x+s • affineFaceNormal (P.frame i))) (f.new x) (Ici 0) 0) ∧
      Integrable (fun x ↦ fluxEntropy (f.new x)-fluxEntropy (f.old x)) P.area ∧
      (∫ x, fluxEntropy (f.new x)-fluxEntropy (f.old x) ∂P.area) ≤ (farCost:ℝ) := by
  let D := stage B p n
  let E := stage B p (n+1)
  let t := octadicScale (exponent v p n)
  have ht : 0 < t := octadicScale_pos _
  obtain ⟨hD,hConn,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B p n
  obtain ⟨hE,hConnE,hUpperE,hLowerE,hContE,_⟩ := r42_finite_stage_geometry B p (n+1)
  obtain ⟨hCone,_,_⟩ := r42_finite_stage_far_cap_geometry B p n
  have hν : ‖L r42Normal‖ = 1 := by rw [L.norm_map,r42Normal_norm]
  have hU := r42_far_site_harmonic_data hD hConn hUpper hLower hCont o ht hlam
  have hV := r42_far_site_harmonic_data hE hConnE hUpperE hLowerE hContE o ht hlam
  have hp := r42_rotated_pole_mem_of_oldGeometry o ht L hOld
  obtain ⟨_,hM,hBulk⟩ := r42_actual_site_exterior_bulk_oriented hD hConn hE hDE hUpper hLowerE
    hCont hContE hGraft o ht hlam L hTrace hOld hDepth hRight hNorm
    (r42_finite_stage_oldSite_approach_oriented B p n o ht L)
  obtain ⟨f,hFloor,hDom,hSlope⟩ := r42_actual_far_atlas_flux_with_domination_oriented hD hUpper hLower o ht hlam
    hU hV hp.1 P hpAway hM.le hBulk hOuter
  have hLocal := r42_finite_old_atlas_square_caps B p n o (L r42Normal) ho hν hlam hOld hRight P
    f.measurable_old (fun i x hx ↦ (hSlope i x hx).1)
  exact ⟨f,hSlope,r42_actual_far_signed_entropy_of_old_squares_oriented hD hLower o ht hlam (hCone o ho)
    hp P f hDom hK hArea hFloor hLocal⟩

#print axioms r42_finite_stage_far_entropy_of_geometry

end

end ABG4.Periodic
