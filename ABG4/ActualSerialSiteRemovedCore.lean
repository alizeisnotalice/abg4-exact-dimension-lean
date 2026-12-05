module

public import ABG4.ActualSerialSiteNearGeometry
public import ABG4.PhysicalEdgeStrip

@[expose] public section
namespace ABG4.ActualSerialSiteRemovedCore

open ABG4.ActualSerialSiteNearGeometry ABG4.ActualSerialSiteNormalization
open ABG4.ActualStageEntropyBalance ABG4.PhysicalMixedLayout ABG4.PhysicalStage
open ABG4.RoundedGenerator ABG4.TaperedGenerator
open Finset Harmonic Set

noncomputable section

private def shellDenominator (m : ℕ) : ℝ :=
  1+15/8+(15/8)^2*(m:ℝ)/2

private theorem shellDenominator_pos (m : ℕ) : 0 < shellDenominator m := by
  unfold shellDenominator
  positivity

private theorem modeAbs_le {m : ℕ} (hm : 1 ≤ m) (k : ℤ × ℤ) (p : Periodic.Phase)
    {z : ℝ} (hz : (15/8:ℝ) ≤ z) :
    |Periodic.phaseMode k m p z| ≤ (shellDenominator m)⁻¹ := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hSqrt := Real.one_le_sqrt.mpr hm'
  have hz0 : 0 ≤ z := by linarith
  have hLinear : (15/8:ℝ) ≤ Real.sqrt (m:ℝ)*z :=
    hz.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSqrt hz0)
  have hSquare : (15/8:ℝ)^2*(m:ℝ) ≤ (Real.sqrt (m:ℝ)*z)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm ((15/8:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz 2) (by positivity)
  have hDen : shellDenominator m ≤ Real.exp (Real.sqrt (m:ℝ)*z) := by
    refine (show shellDenominator m ≤ 1+Real.sqrt (m:ℝ)*z+(Real.sqrt (m:ℝ)*z)^2/2 from ?_).trans
      (Real.quadratic_le_exp_of_nonneg (by positivity))
    unfold shellDenominator
    linarith only [hLinear,hSquare]
  rw [Periodic.phaseMode, neg_mul, Real.exp_neg, abs_mul, abs_of_pos (inv_pos.mpr (Real.exp_pos _))]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.exp_pos _).le) (Real.abs_cos_le_one _)).trans
    ((inv_le_inv₀ (Real.exp_pos _) (shellDenominator_pos m)).mpr hDen)

private theorem shellAbsWeight {m : ℕ} (hm : m ∈ Periodic.shells) :
    1 ≤ m ∧ (∑ _k ∈ Periodic.modes m, |Periodic.weight m|) =
      |(Periodic.numerator m : ℝ)|/10000000 := by
  have h : 1 ≤ m ∧ 0 < (Periodic.modes m).card := by
    simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : (0:ℝ) < (Periodic.modes m).card := by exact_mod_cast h.2
  refine ⟨h.1, ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,Periodic.weight,abs_div,abs_div,abs_of_pos hc,
    abs_of_pos (by norm_num : (0:ℝ)<10000000),mul_comm,div_mul_cancel₀ _ hc.ne']

/-- The Fourier polynomial is positive from normalized height (15/8),
uniformly in phase. The exponential majorant is a finite rational sum. -/
theorem periodicG_pos_of_fifteen_eighths_le (p : Periodic.Phase) {z : ℝ}
    (hz : (15/8:ℝ) ≤ z) : 0 < Periodic.G p z := by
  let weightBound (m : ℕ) := |(Periodic.numerator m : ℝ)|/10000000*(shellDenominator m)⁻¹
  have hNumerical : (∑ m ∈ Periodic.shells, weightBound m) < (15/8:ℝ)-523/500 := by
    norm_num [weightBound, Periodic.shells, Periodic.numerator, shellDenominator,Finset.sum_insert]
  let f (m : ℕ) (k : ℤ × ℤ) := Periodic.weight m*Periodic.phaseMode k m p z
  have hTail : |∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m, f m k| ≤
      ∑ m ∈ Periodic.shells, weightBound m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    obtain ⟨hm1,hMass⟩ := shellAbsWeight hm
    calc
      _ ≤ ∑ k ∈ Periodic.modes m, |f m k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Periodic.modes m, |Periodic.weight m| * (shellDenominator m)⁻¹ := by
        apply Finset.sum_le_sum
        intro k _
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (modeAbs_le hm1 k p hz) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul,hMass]
  change 0 < z-523/500 + ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m, f m k
  linarith only [hz,hNumerical,(abs_le.mp hTail).1]

theorem periodicGraph_height_lt_fifteen_eighths {T : Periodic.Phase → ℝ}
    (d : PeriodicGraphData T) (p : Periodic.Phase) : T p < 15/8 :=
  lt_of_not_ge fun h ↦ (ne_of_gt (periodicG_pos_of_fifteen_eighths_le p h)) (d.root p)

private theorem nodeHeight_le_neg_epsilon_sixteenth {T : Periodic.Phase → ℝ}
    (d : PeriodicGraphData T) (j : NodeIndex)
    (h0 : |(node j).ofLp 0| ≤ core) (h1 : |(node j).ofLp 1| ≤ core) :
    roundedNodeHeight (taperRoot d) j ≤ -epsilon/16 := by
  have hRoot : lowerRoot T (node j) < -epsilon/8 := by
    unfold lowerRoot
    have h := mul_lt_mul_of_pos_left (periodicGraph_height_lt_fifteen_eighths d (scaledPhase (node j)))
      epsilon_pos
    linarith only [h]
  have hRounded := (roundedNodeHeight_bounds (taperRoot d) j (taperRoot_depth d (node j)).2).2.1
  rw [taperRoot_core d h0 h1] at hRounded
  have hQuantum : (1:ℝ)/2^218 < epsilon/16 := by norm_num [epsilon,Certificate.eps]
  linarith only [hRoot,hRounded,hQuantum]

private theorem triangleCoordinate_sub_le_tau (k : Fin 2) (j : Fin meshSize)
    {x y : Ambient 2} (hx : cellCoordinate k j x ∈ Icc (0:ℝ) 1)
    (hy : cellCoordinate k j y ∈ Icc (0:ℝ) 1) :
    |y.ofLp k-x.ofLp k| ≤ (Certificate.tau:ℝ) := by
  have ht : 0 < (Certificate.tau:ℝ) := by
    norm_num [Certificate.tau,Certificate.eps,Certificate.delta]
  have he : y.ofLp k-x.ofLp k = (Certificate.tau:ℝ)*
      (cellCoordinate k j y-cellCoordinate k j x) := by
    simp only [cellCoordinate_apply,meshCoordinate_apply]
    field_simp [ht.ne']
    ring
  rw [he,abs_mul,abs_of_pos ht]
  exact mul_le_of_le_one_right ht.le
    (abs_le.mpr ⟨by linarith only [hy.1,hx.2],by linarith only [hy.2,hx.1]⟩)

private theorem triangle_in_taper_plateau {i : TriangleIndex} {x y : Ambient 2}
    (hx : x ∈ PhysicalEdgeStrip.projectedCore) (hxi : x ∈ triangleCell i)
    (hyi : y ∈ triangleCell i) : |y.ofLp 0| ≤ core ∧ |y.ofLp 1| ≤ core := by
  have hMargin : (Certificate.d:ℝ)+(Certificate.tau:ℝ) ≤ core := by
    norm_num [core,Certificate.d,Certificate.a,Certificate.w,Certificate.tau,
      Certificate.eps,Certificate.delta]
  have hCoord (k : Fin 2) (j : Fin meshSize)
      (hx' : x.ofLp k ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ))
      (hxi' : cellCoordinate k j x ∈ Icc (0:ℝ) 1)
      (hyi' : cellCoordinate k j y ∈ Icc (0:ℝ) 1) : |y.ofLp k| ≤ core := by
    obtain ⟨hLow,hHigh⟩ := abs_le.mp (triangleCoordinate_sub_le_tau k j hxi' hyi')
    exact abs_le.mpr ⟨by linarith only [hLow,hx'.1,hMargin],by linarith only [hHigh,hx'.2,hMargin]⟩
  exact ⟨hCoord 0 i.1 hx.1 hxi.1 hyi.1,hCoord 1 i.2.1 hx.2 hxi.2.1 hyi.2.1⟩

private theorem triangleVertex_eq_node (i : TriangleIndex) (k : Fin 3) :
    ∃ j : NodeIndex, triangleVertex i k = node j := by
  rcases i with ⟨i,j,b⟩
  cases b <;> fin_cases k <;> simp only [triangleVertex, Fin.isValue] <;> first
    | exact ⟨(i.castSucc,j.castSucc), rfl⟩
    | exact ⟨(i.castSucc,j.succ), rfl⟩
    | exact ⟨(i.succ,j.castSucc), rfl⟩
    | exact ⟨(i.succ,j.succ), rfl⟩

/-- Every rounded triangle intersecting the projected core has strictly
negative height there, with an explicit gap after rounding. -/
theorem profile_height_le_neg_epsilon_sixteenth_on_projectedCore {T : Periodic.Phase → ℝ}
    (d : PeriodicGraphData T) {x : Ambient 2} (hx : x ∈ PhysicalEdgeStrip.projectedCore) :
    (profile d).height x ≤ -epsilon/16 := by
  have hDc : (Certificate.d:ℝ) ≤ (Certificate.c:ℝ) := by
    norm_num [Certificate.d,Certificate.c,Certificate.w,Certificate.a]
  have hInside (u : ℝ) (hu : u ∈ Icc (-(Certificate.d:ℝ)) (Certificate.d:ℝ)) :
      u ∈ Icc (-(Certificate.c:ℝ)) (Certificate.c:ℝ) :=
    ⟨(neg_le_neg hDc).trans hu.1,hu.2.trans hDc⟩
  obtain ⟨i,hi⟩ := exists_triangleCell x (hInside _ hx.1) (hInside _ hx.2)
  let f := triangleHeight (roundedNodeHeight (taperRoot d)) i
  have hVertices : Set.range (triangleVertex i) ⊆ f ⁻¹' Iic (-epsilon/16) := by
    rintro y ⟨k,rfl⟩
    have hy := triangleVertex_mem i k
    obtain ⟨h0,h1⟩ := triangle_in_taper_plateau hx hi hy
    obtain ⟨j,hj⟩ := triangleVertex_eq_node i k
    change f (triangleVertex i k) ≤ -epsilon/16
    dsimp [f]
    rw [← interpolant_eq_triangle (roundedNodeHeight (taperRoot d)) hy,hj,interpolant_node]
    exact nodeHeight_le_neg_epsilon_sixteenth d j (hj ▸ h0) (hj ▸ h1)
  have hConv := convexHull_min hVertices ((convex_Iic (-epsilon/16)).affine_preimage f)
  have hBound := hConv (triangleCell_eq_convexHull i ▸ hi)
  change f x ≤ -epsilon/16 at hBound
  rw [profile,roundedProfile_height_triangle _ _ _ hi]
  exact hBound

theorem projectedCore_subset_changedBase {T : Periodic.Phase → ℝ} (d : PeriodicGraphData T) :
    PhysicalEdgeStrip.projectedCore ⊆ r42ChangedBase d := by
  intro x hx
  exact (profile_height_le_neg_epsilon_sixteenth_on_projectedCore d hx).trans_lt
    (div_neg_of_neg_of_pos (neg_neg_of_pos epsilon_pos) (by norm_num))

/-- The old plane over the projected core belongs to the literal removed
surface at every serial graft, in that site's unit coordinates. -/
theorem actual_serial_old_plane_core_subset_removed {T : Periodic.Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ) :
    Periodic.r42ProfileGraph CapProfile.flat '' PhysicalEdgeStrip.projectedCore ⊆
      (serialPlacement (taperRoot d) n).chart ⁻¹' removedSurface B n := by
  rw [actual_serial_removed_unit_surface d B n]
  exact image_mono (projectedCore_subset_changedBase d)

#print axioms periodicG_pos_of_fifteen_eighths_le
#print axioms profile_height_le_neg_epsilon_sixteenth_on_projectedCore
#print axioms actual_serial_old_plane_core_subset_removed

end

end ABG4.ActualSerialSiteRemovedCore
