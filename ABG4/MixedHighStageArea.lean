module

public import ABG4.MixedHighGridCoupling
public import ABG4.TerminalOctadicGrid
public import Mathlib.Geometry.Euclidean.Volume.Measure
import ABG4.PhysicalEntropyFar
import Harmonic.PlanarLayers

@[expose] public section

namespace ABG4.MixedHighStageArea

open Harmonic MeasureTheory Metric MixedHighGridCoupling MixedPhaseGeometry OctadicWhitney
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal

noncomputable section

private theorem projection_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem physicalGap_eq_zero_on_frontier {D : Set (Ambient 3)} (hD : IsOpen D)
    {z : Ambient 3} {r : ℝ} (G : LocalGraphChart D z r) {x : Ambient 3}
    (hx : x ∈ frontier D) (hxB : x ∈ ball z r) : G.physicalGap x = 0 := by
  apply le_antisymm
  · apply le_of_not_gt
    exact fun hp => hx.2 (hD.interior_eq.symm ▸ (G.physicalGap_test hxB).mpr hp)
  · by_contra! hn
    let V := ball z r ∩ {y | G.physicalGap y < 0}
    have hV : IsOpen V := isOpen_ball.inter (isOpen_lt G.continuous_physicalGap continuous_const)
    obtain ⟨y,hy,hyV⟩ := (closure_inter_open_nonempty_iff hV).mp
      ⟨x,frontier_subset_closure hx,hxB,hn⟩
    exact (not_lt_of_ge hyV.2.le) ((G.physicalGap_test hyV.1).mp hy)

private theorem layer_dropLast_eq (x : Ambient 3) : horizontalLayer (x.ofLp 2) (dropLast x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact horizontalLayer_height _ _
  · change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast x).ofLp (x.ofLp 2) j.castSucc = _
    exact Fin.snoc_castSucc _ _ j

private theorem horizontalLayer_castSucc (v : ℝ) (x : Ambient 2) (i : Fin 2) :
    (horizontalLayer v x).ofLp i.castSucc = x.ofLp i := by
  exact Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) _ _ i

private theorem layer_lipschitz {f : Ambient 2 → ℝ}
    (hf : ∀ x y, |f x-f y| ≤ (Certificate.slope:ℝ)*dist x y) :
    LipschitzWith 2 (fun x => horizontalLayer (f x) x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hsq : dist (horizontalLayer (f x) x) (horizontalLayer (f y) y)^2 = dist x y^2 + |f x-f y|^2 := by
    rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_three,Fin.sum_univ_two]
    simp only [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) by decide,
      show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) by decide,
      show (2 : Fin 3) = Fin.last 2 by decide,horizontalLayer_castSucc,horizontalLayer_height,
      Real.dist_eq]
  have hSqF := pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2
  rw [sq_abs] at hsq
  norm_num [Certificate.slope,mul_pow] at hSqF
  change dist _ _ ≤ (2:ℝ)*dist x y
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mp
  rw [hsq]
  nlinarith only [hSqF,sq_nonneg (dist x y)]

private theorem volume_ball_plane_le (x : Ambient 2) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) ≤ ENNReal.ofReal (4*r^2) := by
  let I : Fin 2 → Set ℝ := fun j => Icc (x.ofLp j-r) (x.ofLp j+r)
  have hSub : ball x r ⊆ (WithLp.ofLp (p := 2)) ⁻¹' univ.pi I := by
    intro y hy j _
    have hd := (PiLp.dist_apply_le y x j).trans (mem_ball.mp hy).le
    rw [Real.dist_eq,abs_le] at hd
    exact ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
  refine (measure_mono hSub).trans_eq ?_
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,volume_pi_pi,
    Fin.prod_univ_two]
  simp only [Real.volume_Icc,show ∀ y : ℝ, y+r-(y-r) = 2*r by intro; ring]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem lipschitz_surface_image_le {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {K : NNReal}
    (h : LipschitzWith K f) (s : Set X) :
    μHE[2] (f '' s) ≤ (K : ℝ≥0∞)^2 * μHE[2] s := by
  simp only [Measure.euclideanHausdorffMeasure_def,smul_apply,ENNReal.smul_def,smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  simpa only [Nat.cast_ofNat,ENNReal.rpow_ofNat] using h.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) s

/-- The actual local stage boundary lies on its graph and has normalized
Euclidean area at most `16 r²` in the chart ball. -/
theorem chart_surfaceBall_le {D : Set (Ambient 3)} (hD : IsOpen D) {z : Ambient 3} {r : ℝ}
    (hr : 0 < r) (G : LocalGraphChart D z r) :
    μHE[2] (frontier D ∩ ball z r) ≤ ENNReal.ofReal (16*r^2) := by
  let a := G.chart
  let w := octadicScale a.exponent
  have hw : 0 < w := octadicScale_pos _
  let K : NNReal := ⟨2*w, by positivity⟩
  let lift (x : Ambient 2) := a.place (horizontalLayer (G.height x) x)
  have hLip : LipschitzWith K lift := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (a.place (horizontalLayer (G.height x) x))
      (a.place (horizontalLayer (G.height y) y)) ≤ _
    rw [a.dist_place]
    have h := (layer_lipschitz G.slope).dist_le_mul x y
    change dist _ _ ≤ (2:ℝ) * dist x y at h
    change w * dist _ _ ≤ 2*w*dist x y
    simpa only [mul_left_comm w 2,mul_assoc] using mul_le_mul_of_nonneg_left h hw.le
  let center := dropLast (a.chart.symm z)
  have hC : frontier D ∩ ball z r ⊆ lift '' ball center (r/w) := by
    rintro x ⟨hx,hxB⟩
    let v := a.chart.symm x
    have hx' : a.place v = x := a.chart.apply_symm_apply x
    have hz' : a.place (a.chart.symm z) = z := a.chart.apply_symm_apply z
    have hg := physicalGap_eq_zero_on_frontier hD G hx hxB
    change w * (v.ofLp 2 - G.height (dropLast v)) = 0 at hg
    have hV := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hw.ne')
    refine ⟨dropLast v,mem_ball.mpr ?_,?_⟩
    · apply (projection_dist_le v _).trans_lt
      apply (lt_div_iff₀ hw).mpr
      rw [mul_comm,← a.dist_place,hx',hz']
      exact mem_ball.mp hxB
    · change a.place (horizontalLayer (G.height (dropLast v)) (dropLast v)) = x
      rw [← hV,layer_dropLast_eq,hx']
  calc
    _ ≤ μHE[2] (lift '' ball center (r/w)) := measure_mono hC
    _ ≤ (K : ℝ≥0∞)^2 * μHE[2] (ball center (r/w)) := lipschitz_surface_image_le hLip _
    _ ≤ (K : ℝ≥0∞)^2 * ENNReal.ofReal (4*(r/w)^2) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      gcongr
      exact volume_ball_plane_le center (by positivity)
    _ = _ := by
      have hK : (K : ℝ≥0∞)=ENNReal.ofReal (2*w) := by rw [ENNReal.ofReal_eq_coe_nnreal]; rfl
      rw [hK,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

variable {t : Ambient 2 → ℝ}

/-- The observed aperture on the actual finite-stage first-exit boundary. -/
def stageSurface (B : GeneratorBounds t) (m : ℕ) : Set (Ambient 3) :=
  frontier (preGridStage B m) ∩ openFootprintWindow

theorem measurableSet_stageSurface (B : GeneratorBounds t) (m : ℕ) :
    MeasurableSet (stageSurface B m) :=
  isClosed_frontier.measurableSet.inter isOpen_openFootprintWindow.measurableSet

theorem stageSurface_subset_cube (B : GeneratorBounds t) (m : ℕ) :
    stageSurface B m ⊆ TerminalOctadicGrid.cube := by
  rintro x ⟨hx,hW⟩
  have hOpen : IsOpen (preGridStage B m) := by
    cases m <;> exact fluidStage_open 1 (positiveProfile B) (tree t 1).site _
  have hUpper : upperHalfSpace 2 ⊆ preGridStage B m := by
    cases m <;> exact subset_union_left
  have hSub : preGridStage B m ⊆ horizontalRoot (mixedGraft B 1) := by
    rw [eventualFluid_eq_union_stages]
    cases m with
    | zero => exact subset_iUnion (stage B 1) 0
    | succ n => exact subset_iUnion (stage B 1) (cutoff t 1 n)
  have hLow : -(1/10:ℝ) ≤ x.ofLp 2 := by
    have hClosed : IsClosed {y : Ambient 3 | -(1/10:ℝ) ≤ y.ofLp 2} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    refine closure_minimal (fun y hy => ?_) hClosed (frontier_subset_closure hx)
    exact horizontalRoot_bounded_below (mixedGraft_topology B 1).1 y (hSub hy)
  have hTop : x.ofLp 2 ≤ 0 := by
    apply le_of_not_gt
    intro h
    exact hx.2 (hOpen.interior_eq.symm ▸ hUpper h)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change -1 ≤ x.ofLp 2 ∧ x.ofLp 2 < 1
    exact ⟨by linarith only [hLow],by linarith only [hTop]⟩
  · have hj := abs_lt.mp (hW j)
    exact ⟨by linarith only [hj.1],by linarith only [hj.2]⟩

private theorem preGridStage_graph_chart (B : GeneratorBounds t) (m : ℕ) {x : Ambient 3}
    (hx : x ∈ frontier (preGridStage B m)) :
    Nonempty (LocalGraphChart (preGridStage B m) x (octadicScale m/160)) := by
  have hr : 0 < octadicScale m/160 := div_pos (octadicScale_pos _) (by norm_num)
  cases m with
  | zero =>
    exact finite_stage_graph_chart B 1 (profileSlope_of_generatorBounds B 1) hr 0
      (fun _ h => (Nat.not_lt_zero _ h).elim) hx
  | succ n =>
    apply finite_stage_graph_chart B 1 (profileSlope_of_generatorBounds B 1) hr (cutoff t 1 n) _ hx
    intro j hj
    have h := OctadicWhitney.width_antitone (((cutoff_spec t 1 n j).mp hj).trans (Nat.le_succ n))
    linarith only [h]

private theorem same_cell_dist_lt {m : ℕ} {x y : Ambient 3}
    (hx : x ∈ TerminalOctadicGrid.cube) (hy : y ∈ TerminalOctadicGrid.cube)
    (h : TerminalOctadicGrid.label m x = TerminalOctadicGrid.label m y) :
    dist x y < 2*octadicScale m := by
  have hcoord (i : Fin 3) : dist (x.ofLp i) (y.ofLp i) < octadicScale m := by
    obtain ⟨hL,hR⟩ := TerminalOctadicGrid.label_halfOpen (m := m) hx i
    obtain ⟨hL',hR'⟩ := TerminalOctadicGrid.label_halfOpen (m := m) hy i
    rw [← h] at hL' hR'
    change ((_ : ℝ)*octadicScale m) ≤ x.ofLp i + 1 at hL
    change (_ < (_ + 1)*octadicScale m) at hR hR'
    change ((_ : ℝ)*octadicScale m) ≤ y.ofLp i + 1 at hL'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hL,hR,hL',hR']
  apply (sq_lt_sq₀ dist_nonneg (mul_nonneg (by norm_num) (octadicScale_pos m).le)).mp
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2+
    dist (x.ofLp 2) (y.ofLp 2)^2 < (2*octadicScale m)^2
  have h0 := pow_lt_pow_left₀ (hcoord 0) dist_nonneg (show (2:ℕ) ≠ 0 by decide)
  have h1 := pow_lt_pow_left₀ (hcoord 1) dist_nonneg (show (2:ℕ) ≠ 0 by decide)
  have h2 := pow_lt_pow_left₀ (hcoord 2) dist_nonneg (show (2:ℕ) ≠ 0 by decide)
  nlinarith only [h0,h1,h2,sq_nonneg (octadicScale m)]

noncomputable def gridCapConstant : ℝ := 2^70

theorem gridCapConstant_pos : 0 < gridCapConstant := by norm_num [gridCapConstant]

/-- Uniform normalized Euclidean surface area for every cell of the actual
centered width grid, including the unmodified initial plane at `m = 0`. -/
theorem actual_preGridStage_cap_area (B : GeneratorBounds t) (m : ℕ)
    (i : TerminalOctadicGrid.Alphabet m) :
    μHE[2] (stageSurface B m ∩ TerminalOctadicGrid.label m ⁻¹' {i}) ≤
      ENNReal.ofReal (gridCapConstant*octadicScale m^2) := by
  let S := stageSurface B m ∩ TerminalOctadicGrid.label m ⁻¹' {i}
  change μHE[2] S ≤ _
  rcases S.eq_empty_or_nonempty with h | ⟨x₀,hx₀⟩
  · simp [h]
  let w := octadicScale m
  have hw : 0 < w := octadicScale_pos _
  let normalize (x : Ambient 3) := w⁻¹ • (x-x₀)
  let locate (z : Ambient 3) := x₀+w • z
  have hBack (x : Ambient 3) : locate (normalize x) = x := by
    simp only [locate,normalize,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
    abel
  have hDist (x y : Ambient 3) : dist (locate x) (locate y) = w*dist x y := by
    simp only [locate,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos hw]
  have hIn : normalize '' S ⊆ ball (0 : Ambient 3) (16^(0+1)) := by
    rintro _ ⟨x,hx,rfl⟩
    have hd := same_cell_dist_lt (stageSurface_subset_cube B m hx.1)
      (stageSurface_subset_cube B m hx₀.1) ((mem_singleton_iff.mp hx.2).trans
        (mem_singleton_iff.mp hx₀.2).symm)
    have hh : locate 0 = x₀ := by simp [locate]
    rw [← hBack x,← hh,hDist] at hd
    rw [mul_comm 2 (octadicScale m)] at hd
    have hd' := (lt_of_mul_lt_mul_left hd hw.le : dist (normalize x) 0 < 2)
    exact mem_ball.mpr (hd'.trans (by norm_num))
  obtain ⟨Z,hCard,hZ,hCover⟩ := PhysicalEntropyFar.shell_cap_cover 0 0 hIn
  let cap (z : Ambient 3) := frontier (preGridStage B m) ∩ ball (locate z) (w/160)
  have hI : S ⊆ ⋃ z ∈ Z, cap z := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hCover (mem_image_of_mem normalize hx))
    obtain ⟨hzZ,hxz⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hzZ,hx.1.1,mem_ball.mpr ?_⟩⟩
    rw [← hBack x,hDist]
    have hh := mul_lt_mul_of_pos_left (mem_ball.mp hxz) hw
    linarith only [hh,hw]
  have hD : IsOpen (preGridStage B m) := by
    cases m <;> exact fluidStage_open 1 (positiveProfile B) (tree t 1).site _
  have hBall (z : Ambient 3) (hz : z ∈ Z) : μHE[2] (cap z) ≤ ENNReal.ofReal (w^2) := by
    obtain ⟨x,hx,hEq⟩ := hZ hz
    have hloc : locate z = x := by rw [← hEq,hBack]
    have hc : locate z ∈ frontier (preGridStage B m) := hloc.symm ▸ hx.1.1
    obtain ⟨G⟩ := preGridStage_graph_chart B m hc
    exact (chart_surfaceBall_le hD (div_pos hw (by norm_num)) G).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg w]))
  calc
    μHE[2] S ≤ μHE[2] (⋃ z ∈ Z, cap z) := measure_mono hI
    _ ≤ ∑ z ∈ Z, μHE[2] (cap z) := measure_biUnion_finset_le Z cap
    _ ≤ ∑ _z ∈ Z, ENNReal.ofReal (w^2) := Finset.sum_le_sum fun z hz => hBall z hz
    _ ≤ ENNReal.ofReal (gridCapConstant*w^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hCard' : (Z.card : ℝ) ≤ gridCapConstant := by
        unfold gridCapConstant
        exact_mod_cast (by simpa only [Nat.mul_zero,Nat.add_zero] using hCard : Z.card ≤ 2^70)
      rw [← ENNReal.ofReal_natCast Z.card,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCard' (sq_nonneg _))

/-- The physical area on the aperture of the actual pre-grid exit surface. -/
def stageSurfaceMeasure (B : GeneratorBounds t) (m : ℕ) : Measure (Ambient 3) :=
  (μHE[2] : Measure (Ambient 3)).restrict (stageSurface B m)

theorem stageSurfaceMeasure_cell_le (B : GeneratorBounds t) (m : ℕ)
    (i : TerminalOctadicGrid.Alphabet m) :
    stageSurfaceMeasure B m (TerminalOctadicGrid.label m ⁻¹' {i}) ≤
      ENNReal.ofReal (gridCapConstant*octadicScale m^2) := by
  rw [stageSurfaceMeasure,Measure.restrict_apply (TerminalOctadicGrid.measurableSet_label_fiber m i),
    inter_comm]
  exact actual_preGridStage_cap_area B m i

instance stageSurfaceMeasure_isFiniteMeasure (B : GeneratorBounds t) (m : ℕ) :
    IsFiniteMeasure (stageSurfaceMeasure B m) := by
  constructor
  let C (i : TerminalOctadicGrid.Alphabet m) := TerminalOctadicGrid.label m ⁻¹' {i}
  have hCover : (⋃ i, C i) = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨TerminalOctadicGrid.label m x,rfl⟩
  rw [← hCover]
  refine (measure_iUnion_le C).trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ =>
    (stageSurfaceMeasure_cell_le B m i).trans_lt ENNReal.ofReal_lt_top

end
end ABG4.MixedHighStageArea
