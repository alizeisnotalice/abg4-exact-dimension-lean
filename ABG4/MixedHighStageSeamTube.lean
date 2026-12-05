module

public import ABG4.MixedHighStageFluxGrowth
public import ABG4.FiniteLineTubeCover
import Mathlib.Tactic

/-! Geometric decay of the actual finite-stage aperture mass near the affine seams. -/

@[expose] public section
namespace ABG4.MixedHighStageSeamTube

open ABG4.Periodic ABG4.Rellich FiniteLineTubeCover Harmonic MeasureTheory Metric
open MixedHighGridCoupling MixedHighStageArea MixedHighStageEntropy MixedHighStageFluxGrowth
open MixedHighStageTrace MixedHighStageTraceGeometry MixedPhaseGeometry OrganizedSites
open PhysicalMixedLayout PhysicalStage RoundedGenerator Set
open scoped ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem image_affineSeam_isometric_range (S : AffineSeam (Ambient 3))
    (hDim : Module.finrank ℝ S.direction = 1)
    (T : Ambient 3 →ᵃ[ℝ] Ambient 3) (hT : Function.Injective T) :
    ∃ f : ℝ → Ambient 3, Isometry f ∧ T '' S.carrier = range f := by
  obtain ⟨v, hv, hv₀⟩ := S.direction.ne_bot_iff.mp
    (Submodule.isAtom_iff_finrank_eq_one.mpr hDim).ne_bot
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hDim hv hv₀
  have hTv : T.linear v ≠ 0 := fun h => hv₀ ((T.linear_injective_iff.mpr hT) (h.trans (map_zero _).symm))
  obtain ⟨f, hf, hRange⟩ := exists_isometry_range_affine_line (T S.base) (T.linear v) hTv
  have hMap (c : ℝ) : T (S.base + c • v) = T S.base + c • T.linear v := by
    simpa only [vadd_eq_add, map_smul, add_comm] using T.map_vadd S.base (c • v)
  refine ⟨f, hf, ?_⟩
  rw [hRange]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y-S.base ∈ S.direction at hy
    rw [hspan] at hy
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c, ?_⟩
    change T S.base + c • T.linear v = T y
    rw [← hMap, hc, add_sub_cancel]
  · rintro ⟨c,rfl⟩
    refine ⟨S.base+c • v, ?_, hMap c⟩
    change S.base+c • v-S.base ∈ S.direction
    rw [add_sub_cancel_left]
    exact S.direction.smul_mem _ hv

/-- The finite index set records a site and one of its transformed physical seam lines. -/
abbrev StageLineIndex (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :=
  Σ j : Fin N, CapProfilePhysicalSeamIndex
    (profileAt p (positiveProfile B) ((tree t p).site j).generation)

/-- The literal finite-stage seam set is a finite union of isometrically parametrized lines. -/
theorem finiteStageSeams_isometric_ranges (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :
    ∃ f : StageLineIndex B p N → ℝ → Ambient 3,
      (∀ i, Isometry (f i)) ∧ finiteStageSeams B p N = ⋃ i, range (f i) := by
  have hLine (i : StageLineIndex B p N) :
      let a := (tree t p).site i.1
      let P := profileAt p (positiveProfile B) a.generation
      ∃ f : ℝ → Ambient 3, Isometry f ∧
        a.placement.chart '' (capProfilePhysicalSeam P i.2).carrier = range f := by
    intro a P
    exact image_affineSeam_isometric_range (capProfilePhysicalSeam P i.2)
      (finrank_capProfilePhysicalSeam P i.2) (chartAffine a.placement) a.placement.chart.injective
  choose f hf he using hLine
  refine ⟨f, hf, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨j, i⟩, he ⟨j, i⟩ ▸ mem_image_of_mem _ hi⟩
  · intro hx
    obtain ⟨⟨j, i⟩, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := (he ⟨j, i⟩).symm ▸ hi
    exact mem_iUnion.mpr ⟨j, mem_image_of_mem _ (mem_iUnion.mpr ⟨i, hy⟩)⟩

/-- The open seam tube for the actual pre-grid stage, over the full finite line family. -/
def stageSeamTube (B : GeneratorBounds t) (m : ℕ) (r : ℝ) : Set (Ambient 3) :=
  tube (finiteStageSeams B 1 (preGridStageIndex t m)) r

theorem isOpen_stageSeamTube (B : GeneratorBounds t) (m : ℕ) (r : ℝ) :
    IsOpen (stageSeamTube B m r) := isOpen_tube _ _

theorem mem_stageSeamTube (B : GeneratorBounds t) (m : ℕ) {r : ℝ} {x : Ambient 3} :
    x ∈ stageSeamTube B m r ↔ ∃ y ∈ finiteStageSeams B 1 (preGridStageIndex t m), dist x y < r :=
  mem_tube

private theorem stageSurface_subset_closedBall (B : GeneratorBounds t) (m : ℕ) :
    stageSurface B m ⊆ closedBall 0 2 := by
  intro x hx
  have hc := stageSurface_subset_cube B m hx
  have hCoord (i : Fin 3) : dist (x.ofLp i) ((0 : Ambient 3).ofLp i) ^ 2 ≤ 1 := by
    have hi := hc i
    have hAbs : |x.ofLp i| ≤ 1 := abs_le.mpr ⟨hi.1, hi.2.le⟩
    rw [Real.dist_eq, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  apply mem_closedBall.mpr
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
  linarith only [hCoord 0, hCoord 1, hCoord 2]

/-- At every fixed physical stage, the aperture mass within a quarter of the growth radius
of the actual seams is bounded by a geometric tail. The constants are allowed to depend
on the finite stage. -/
theorem actual_stage_seam_tube_mass (B : GeneratorBounds t) (m : ℕ) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ k : ℕ,
        let r := ((L^k)^2)⁻¹
        (stageGridExitLaw B m).real (stageSeamTube B m (r/4)) ≤
          C*(4/L^k + (1/10)*(q^k).toReal) := by
  let ν := stageGridExitLaw B m
  let S := stageSurface B m
  let N := (Fintype.card (StageLineIndex B 1 (preGridStageIndex t m)) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let _ : IsFiniteMeasure ν := stageGridExitLaw_isFiniteMeasure B m
  obtain ⟨f,hIso,hLines⟩ := finiteStageSeams_isometric_ranges B 1 (preGridStageIndex t m)
  obtain ⟨A,L,hA,hL,q,hq₀,hq₁,hGrowth⟩ := actual_finiteStage_flux_geometric_growth B m
  have hL₀ : 0 < L := zero_lt_one.trans hL
  let C := A*(49*N+1)
  have hC : 0 < C := mul_pos hA (by linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 49) hN])
  refine ⟨C,L,hC,hL,q,hq₀,hq₁,?_⟩
  intro k r
  let ε := 4/L^k + (1/10)*(q^k).toReal
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    apply (inv_le_one₀ (by positivity)).2
    exact one_le_pow₀ (one_le_pow₀ hL.le)
  obtain ⟨centers,hCenters,hCard,hCover⟩ :=
    exists_cover_finite_line_tube f hIso 0 (by norm_num : (0:ℝ) ≤ 3) hr S
  have hClip : S ∩ stageSeamTube B m (r/4) ⊆
      S ∩ tube (⋃ i, range (f i) ∩ closedBall 0 3) (r/4) := by
    rintro x ⟨hx,hTube⟩
    obtain ⟨y,hy,hxy⟩ := (mem_stageSeamTube B m).mp hTube
    have hY : y ∈ closedBall (0 : Ambient 3) 3 := by
      have hx₂ := mem_closedBall.mp (stageSurface_subset_closedBall B m hx)
      rw [dist_comm] at hxy
      exact mem_closedBall.mpr (by linarith only [dist_triangle y x 0, hxy,hx₂,hr₁])
    rw [hLines] at hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨hx,mem_tube.mpr ⟨y,mem_iUnion.mpr ⟨i,hi,hY⟩,hxy⟩⟩
  have hSupport : ν Sᶜ = 0 := by
    change stageGridExitLaw B m (stageSurface B m)ᶜ = 0
    rw [stageGridExitLaw_eq_planarFlux, Measure.restrict_apply (measurableSet_stageSurface B m).compl,
      compl_inter_self,measure_empty]
  have hMassEq : ν.real (stageSeamTube B m (r/4)) = ν.real (S ∩ stageSeamTube B m (r/4)) := by
    unfold Measure.real
    rw [inter_comm,measure_inter_conull hSupport]
  have hBall (z : Ambient 3) (hz : z ∈ S) : ν.real (ball z r) ≤ A*r*ε := hGrowth z hz.1 k
  have hCardMul : (centers.card : ℝ)*r ≤ N*49 := calc
    _ ≤ (N*(16*3/r+1))*r := mul_le_mul_of_nonneg_right hCard hr.le
    _ = N*(48+r) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr₁]) hN
  calc
    _ = ν.real (S ∩ stageSeamTube B m (r/4)) := hMassEq
    _ ≤ (centers.card : ℝ)*(A*r*ε) :=
      measureReal_le_card_mul_of_ball_cover ν hCenters (hClip.trans hCover) hBall
    _ = A*((centers.card : ℝ)*r)*ε := by ring
    _ ≤ A*(49*N+1)*ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      apply mul_le_mul_of_nonneg_left _ hA.le
      linarith only [hCardMul]

end
end ABG4.MixedHighStageSeamTube
