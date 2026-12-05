module

public import ABG4.ActualSerialFarExterior
public import ABG4.ActualSerialSiteFarAtlas
public import ABG4.PhysicalGroupFlatBall
public import ABG4.RellichR42FarFiniteEntropy
public import ABG4.RellichR42FarSerialGeometry

@[expose] public section
namespace ABG4.ActualSerialSiteFarAtlas

open ABG4.ActualSerialFarAtlas ABG4.ActualSerialSiteNormalization ABG4.ActualStageEntropyBalance
open ABG4.MixedPhaseGeometry ABG4.Periodic ABG4.PhysicalEntropyNear ABG4.PhysicalFarGreen
open ABG4.PhysicalGroupFlatBall ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.ReflectedKernel
open ABG4.RoundedGenerator Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

private theorem r42_far_center_frontier_of_flat {D : Set Space} (hD : IsOpen D)
    (o n : Space) (hn : ‖n‖ = 1) {w : ℝ} (hw : 0 < w)
    (hOld : ∀ x, ‖x-o‖ ≤ (74/100:ℝ)*w → (x ∈ D ↔ 0 < plateHeight n (x-o))) :
    o ∈ frontier D := by
  have hOut : o ∉ D := by
    rw [hOld o (by rw [sub_self,norm_zero]; positivity),sub_self,map_zero]
    exact lt_irrefl _
  let ray (s : ℝ) := o+s • n
  have hC : Continuous ray := by dsimp [ray]; fun_prop
  have hl : Tendsto ray (𝓝[Ioi 0] 0) (𝓝 o) := by
    simpa only [ray,zero_smul,add_zero] using
      ((hC.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (show 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds))
  have hRay : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, ray s ∈ D := by
    have hB := hl.eventually (Metric.ball_mem_nhds o (by positivity : 0 < (74/100:ℝ)*w))
    filter_upwards [hB,(self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, 0 < s)] with s hs ht
    have hBound : ‖ray s-o‖ ≤ (74/100:ℝ)*w := (by
      simpa only [mem_ball,dist_eq_norm] using hs : ‖ray s-o‖ < (74/100:ℝ)*w).le
    apply (hOld (ray s) hBound).2
    change 0 < plateHeight n (o+s • n-o)
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,plateHeight_apply,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
    exact ht
  exact ⟨mem_closure_of_tendsto hl hRay, fun h ↦ hOut (hD.interior_eq ▸ h)⟩

private theorem r42_far_serial_odd_derivative {D : Set Space}
    (Q : OctadicPlacement) (lam : ℝ)
    (data : R42FlatOldSiteData (r42ChartOldProfile Q D (octadicScale Q.exponent*lam))) :
    HasDerivAt (fun s : ℝ ↦ oddHalfBallData (plateReflection (pole 1)) (plateHeight (pole 1))
      (r42PostSitePotential D Q.center (octadicScale Q.exponent) lam ∘ Q.frame) (s • pole 1)) 1 0 := by
  rw [← r42Normal_eq_farPole]
  refine data.normalized.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 37/50 by norm_num)] with s hs
  have hn : ‖s • r42Normal‖ ≤ (37/50:ℝ) := by
    rw [norm_smul,r42Normal_norm,mul_one,Real.norm_eq_abs]
    exact (show |s| < (37/50:ℝ) from by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hs).le
  have hm : ‖plateReflection r42Normal (s • r42Normal)‖ ≤ (37/50:ℝ) := by
    rw [(plateReflection r42Normal).norm_map]
    exact hn
  unfold oddHalfBallData
  split_ifs <;> rw [r42_chartOldProfile_matches _ _ _ (by assumption)] <;> rfl

/-- The exact shared far part of the serial entropy ledger, in the marked
site coordinates and for its actual physical incident slope. -/
theorem actualSerial_far_signed_entropy {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : HasDerivWithinAt
      (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        ((serialPlacement v n).center + s • r42ChartNormal (serialPlacement v n))) lam (Ici 0) 0) :
    let Q := serialPlacement v n
    let d := fun y : Space ↦ fluxEntropy (unitSiteDensity B Q lam (n+1) y) -
      fluxEntropy (unitSiteDensity B Q lam n y)
    let S := (Q.chart ⁻¹' sharedSurface B n) ∩ {y | (42/100:ℝ) < ‖y‖}
    let σ := (μHE[2] : Measure Space)
    IntegrableOn d S σ ∧ (∫ y in S, d y ∂σ) ≤ (farCost:ℝ) := by
  let Q := serialPlacement v n
  let D := stage B 1 n
  let E := stage B 1 (n+1)
  let o := Q.center
  let w := octadicScale Q.exponent
  let A := r42PostSiteDomain D o w
  let p := Q.frame (pole (1/8))
  have hw : 0 < w := octadicScale_pos _
  obtain ⟨hD,_,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B 1 n
  have hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100) := by
    rw [show (74/100:ℝ) = 37/50 by norm_num]
    exact actual_serial_old_comparison_closedBall B 1 n
  have hOld := r42_chart_world_flat Q hFlat
  have ho := r42_far_center_frontier_of_flat hD o (r42ChartNormal Q)
    (r42_chartNormal_norm Q) hw hOld
  have hNorm := r42_far_serial_odd_derivative Q lam
    (r42_chartOldProfile_data Q hD hUpper hLower hCont hFlat hlam hRight)
  obtain ⟨hDE,hGraft,hTrace,hDepth⟩ := r42_serial_graft_geometry B 1 n
  have hp := r42_rotated_pole_mem_of_oldGeometry o hw Q.frame hOld
  have hpn : ‖p‖ < (42/100:ℝ) := by
    rw [show ‖p‖ = ‖pole (1/8)‖ from Q.frame.norm_map _]
    rw [pole,PiLp.norm_single,Real.norm_eq_abs]
    norm_num
  obtain ⟨P₀,hP₀,hArea₀,_,_,_⟩ := actual_site_r42_far_atlas B n
  have hP₀' : P₀.region ⊆ farShared B n (n+1) o w := by
    rw [hP₀]
    exact sdiff_subset
  obtain ⟨P,hP,hAreaP,hAvoid⟩ := P₀.exists_avoiding_pole (r42PostSiteDomain_isOpen hD o w) p hp.1 hpn
    (fun _ hy ↦ (hP₀' hy).1.1)
  have hPS : P.region ⊆ farShared B n (n+1) o w := by
    rw [hP]
    exact hP₀'
  let K := oldFloorExceptional o w hw
  have hK : MeasurableSet K := (isCompact_oldFloorExceptional o w hw).measurableSet
  have hArea : P.area K < ⊤ := actual_r42_far_atlas_finite_exceptional B n (n+1) o w hw P hPS
  obtain ⟨f,hSlope,hInt,hBd⟩ := r42_finite_stage_far_entropy_of_geometry B 1 n o Q.frame hlam
    ho hDE hGraft hTrace hOld (hDepth hOld) hRight hNorm P hAvoid hK hArea
    (actual_r42_far_atlas_outer_plane B n (n+1) o w hw P hPS)
  have hFar : axialSiteFarSurface B n = farShared B n (n+1) o w :=
    axialSiteFarSurface_eq_normalized_frontiers B n
  have hAx : P.area = (μHE[2] : Measure Space).restrict (axialSiteFarSurface B n) := by
    rw [hAreaP,hArea₀,hFar]
    rfl
  have hAxSub : P.region ⊆ axialSiteFarSurface B n := by
    rw [hFar]
    exact hPS
  obtain ⟨hOldDensity,hNewDensity⟩ :=
    actualSerial_far_atlas_densities B n hlam P f hAxSub hSlope
  obtain ⟨hAxInt,hAxEq⟩ := actualSerial_far_entropy_of_atlas B n lam P.area hAx
    hOldDensity hNewDensity hInt
  have hTurn := actualSerial_far_entropy_rotate B n lam
  exact ⟨hTurn.1.mpr hAxInt,hTurn.2.le.trans (hAxEq.le.trans hBd)⟩

#print axioms actualSerial_far_signed_entropy

end

end ABG4.ActualSerialSiteFarAtlas
