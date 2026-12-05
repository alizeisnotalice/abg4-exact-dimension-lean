module

public import ABG4.PhysicalAge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace ABG4.PhysicalEdgeStrip
open Set Metric MeasureTheory Harmonic PhysicalStage RoundedGenerator OctadicWhitney
open scoped ENNReal

/-- The paper's edge strips in the projected coordinates of a site. -/
noncomputable def planarMarkedStrip (r : ℝ) : Set (Ambient 2) :=
  ⋃ i : FacetIndex, ⋃ y : frontier (markedCell i), ball (y : Ambient 2) r

theorem isOpen_planarMarkedStrip (r : ℝ) : IsOpen (planarMarkedStrip r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem projectedEdgeStrip_eq (parent : OctadicPlacement) (r : ℝ) :
    PhysicalAge.projectedEdgeStrip parent r =
      (fun x => dropLast (parent.chart.symm x)) ⁻¹' planarMarkedStrip r := rfl

noncomputable def meshAxis (i : Fin meshSize) : ℝ := (r42MeshAxis i.val : ℝ)

private theorem tau_pos : 0 < (Certificate.tau : ℝ) := by
  norm_num [Certificate.tau, Certificate.eps, Certificate.delta]

private theorem meshAxis_def (i : Fin meshSize) :
    meshAxis i = -(Certificate.c : ℝ) + (i.val : ℝ) * (Certificate.tau : ℝ) := by
  simp [meshAxis, r42MeshAxis]

private theorem meshAxis_add_tau (i : Fin meshSize) :
    meshAxis i + (Certificate.tau : ℝ) = (r42MeshAxis (i.val+1) : ℝ) := by
  rw [meshAxis, ← Rat.cast_add]
  congr 1
  linarith only [r42_meshAxis_step i.val]

/-- One complete horizontal mesh square, including its four closed sides. -/
noncomputable def meshSquare (i j : Fin meshSize) : Set (Ambient 2) :=
  {x | x.ofLp 0 ∈ Icc (meshAxis i) (meshAxis i + (Certificate.tau : ℝ)) ∧
       x.ofLp 1 ∈ Icc (meshAxis j) (meshAxis j + (Certificate.tau : ℝ))}

private def xy (x : Ambient 2) : ℝ × ℝ := (x.ofLp 0, x.ofLp 1)

private theorem volume_preserving_xy : MeasurePreserving xy volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem measurableSet_meshSquare (i j : Fin meshSize) : MeasurableSet (meshSquare i j) :=
  volume_preserving_xy.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_meshSquare (i j : Fin meshSize) :
    volume (meshSquare i j) = ENNReal.ofReal ((Certificate.tau : ℝ)^2) := by
  change volume (xy ⁻¹' (Icc _ _ ×ˢ Icc _ _)) = _
  rw [volume_preserving_xy.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [add_sub_cancel_left, pow_two, ENNReal.ofReal_mul tau_pos.le]

private def sideFirst (a b τ r : ℝ) : Set (ℝ × ℝ) :=
  (Icc a (a+r) ×ˢ Icc b (b+τ)) ∪ (Icc (a+τ-r) (a+τ) ×ˢ Icc b (b+τ))

private def sideSecond (a b τ r : ℝ) : Set (ℝ × ℝ) :=
  (Icc a (a+τ) ×ˢ Icc b (b+r)) ∪ (Icc a (a+τ) ×ˢ Icc (b+τ-r) (b+τ))

private def diagonalStrip (a b τ s : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc a (a+τ) ∧ x.2 ∈ Icc (x.1+(b-a)-s) (x.1+(b-a)+s)}

private theorem measurableSet_diagonalStrip (a b τ s : ℝ) : MeasurableSet (diagonalStrip a b τ s) :=
  (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (measurable_fst.add_const _ |>.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const _ |>.add_const _)))

private theorem volume_axis_rectangle (a b t u : ℝ) (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)) (Icc a (a+t) ×ˢ Icc b (b+u)) = ENNReal.ofReal (t*u) := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [add_sub_cancel_left, ENNReal.ofReal_mul ht]

private theorem volume_sideFirst (a b : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) :
    volume (sideFirst a b τ r) ≤ ENNReal.ofReal (2*r*τ) := by
  unfold sideFirst
  have h := measure_union_le (μ := (volume : Measure (ℝ × ℝ)))
    (Icc a (a+r) ×ˢ Icc b (b+τ)) (Icc (a+τ-r) (a+τ) ×ˢ Icc b (b+τ))
  have hfar : (volume : Measure (ℝ × ℝ)) (Icc (a+τ-r) (a+τ) ×ˢ Icc b (b+τ)) =
      ENNReal.ofReal (r*τ) := by
    simpa only [sub_add_cancel] using volume_axis_rectangle (a+τ-r) b r τ hr
  rw [volume_axis_rectangle _ _ _ _ hr, hfar,
    ← ENNReal.ofReal_add (mul_nonneg hr hτ) (mul_nonneg hr hτ)] at h
  convert h using 2
  ring

private theorem volume_sideSecond (a b : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) :
    volume (sideSecond a b τ r) ≤ ENNReal.ofReal (2*r*τ) := by
  unfold sideSecond
  have h := measure_union_le (μ := (volume : Measure (ℝ × ℝ)))
    (Icc a (a+τ) ×ˢ Icc b (b+r)) (Icc a (a+τ) ×ˢ Icc (b+τ-r) (b+τ))
  have hfar : (volume : Measure (ℝ × ℝ)) (Icc a (a+τ) ×ˢ Icc (b+τ-r) (b+τ)) =
      ENNReal.ofReal (τ*r) := by
    simpa only [sub_add_cancel] using volume_axis_rectangle a (b+τ-r) τ r hτ
  rw [volume_axis_rectangle _ _ _ _ hτ, hfar,
    ← ENNReal.ofReal_add (mul_nonneg hτ hr) (mul_nonneg hτ hr)] at h
  convert h using 2
  ring

private theorem volume_diagonalStrip (a b : ℝ) {τ s : ℝ} (hτ : 0 ≤ τ) :
    volume (diagonalStrip a b τ s) = ENNReal.ofReal (τ*(2*s)) := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply (measurableSet_diagonalStrip _ _ _ _)]
  have hSection (x : ℝ) : Prod.mk x ⁻¹' diagonalStrip a b τ s =
      if x ∈ Icc a (a+τ) then Icc (x+(b-a)-s) (x+(b-a)+s) else ∅ := by
    ext y
    change (x ∈ Icc a (a+τ) ∧ y ∈ Icc (x+(b-a)-s) (x+(b-a)+s)) ↔ _
    by_cases hx : x ∈ Icc a (a+τ)
    · rw [ite_eq_left hx]
      exact ⟨And.right, fun h => ⟨hx, h⟩⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h => (hx h.1).elim, fun h => h.elim⟩
  simp_rw [hSection]
  have hF (x : ℝ) :
      volume (if x ∈ Icc a (a+τ) then Icc (x+(b-a)-s) (x+(b-a)+s) else ∅) =
        (Icc a (a+τ)).indicator (fun _ => ENNReal.ofReal (2*s)) x := by
    by_cases hx : x ∈ Icc a (a+τ)
    · rw [ite_eq_left hx, indicator_of_mem hx, Real.volume_Icc]
      congr 1
      ring
    · simp [hx]
  simp_rw [hF]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    add_sub_cancel_left, mul_comm, ← ENNReal.ofReal_mul hτ]

private theorem coordinate_diff_le_dist (x y : Ambient 2) (k : Fin 2) :
    |x.ofLp k-y.ofLp k| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x-y) k

private theorem diagonal_diff_le_dist (x y : Ambient 2) :
    |(x.ofLp 1-x.ofLp 0) - (y.ofLp 1-y.ofLp 0)| ≤ (3/2) * dist x y := by
  let dx := x.ofLp 0-y.ofLp 0
  let dy := x.ofLp 1-y.ofLp 1
  have hdist : dist x y ^ 2 = dx^2+dy^2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    simp [dx, dy, Real.dist_eq]
  rw [show (x.ofLp 1-x.ofLp 0) - (y.ofLp 1-y.ofLp 0) = dy-dx by dsimp [dx,dy]; ring]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, hdist]
  nlinarith [sq_nonneg (dx+dy), sq_nonneg dx, sq_nonneg dy]

private theorem meshAxis_bounds (i : Fin meshSize) :
    -(Certificate.c : ℝ) ≤ meshAxis i ∧ meshAxis i + (Certificate.tau : ℝ) ≤ (Certificate.c : ℝ) := by
  have lo := r42_meshNode_inside (fun _ => ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩) 0
  have hi := r42_meshNode_inside (fun _ => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) 0
  exact ⟨lo.1, meshAxis_add_tau i ▸ hi.2⟩

private theorem cellCoordinate_strict {k : Fin 2} {i : Fin meshSize} {y : Ambient 2}
    (hy : y.ofLp k ∈ Ioo (meshAxis i) (meshAxis i + (Certificate.tau : ℝ))) :
    cellCoordinate k i y ∈ Ioo (0 : ℝ) 1 := by
  rw [meshAxis_def] at hy
  rw [mem_Ioo, cellCoordinate_apply, meshCoordinate_apply]
  constructor
  · rw [sub_pos, lt_div_iff₀ tau_pos]
    linarith only [hy.1]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ tau_pos, add_mul, one_mul]
    linarith only [hy.2]

private theorem index_eq_from_strict_cell {k : Fin 2} {i j : Fin meshSize} {y : Ambient 2}
    (hi : cellCoordinate k i y ∈ Ioo (0 : ℝ) 1) (hj : cellCoordinate k j y ∈ Icc (0 : ℝ) 1) :
    i = j := by
  change 0 < cellCoordinate k i y ∧ cellCoordinate k i y < 1 at hi
  change 0 ≤ cellCoordinate k j y ∧ cellCoordinate k j y ≤ 1 at hj
  simp only [cellCoordinate_apply] at hi hj
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hn : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith only [hn, hi.2, hj.1]
  · exact h
  · have hn : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith only [hn, hj.2, hi.1]

private theorem strict_triangle_mem_interior {i j : Fin meshSize} {y : Ambient 2}
    (hy0 : cellCoordinate 0 i y ∈ Ioo (0 : ℝ) 1)
    (hy1 : cellCoordinate 1 j y ∈ Ioo (0 : ℝ) 1) (b : Bool)
    (hd : if b then cellCoordinate 1 j y < cellCoordinate 0 i y
      else cellCoordinate 0 i y < cellCoordinate 1 j y) :
    y ∈ interior (triangleCell (i,j,b)) := by
  let u := cellCoordinate 0 i
  let v := cellCoordinate 1 j
  let K := (u ⁻¹' Ioo (0 : ℝ) 1) ∩ (v ⁻¹' Ioo (0 : ℝ) 1)
  have hU : Continuous u := u.continuous_of_finiteDimensional
  have hV : Continuous v := v.continuous_of_finiteDimensional
  have hK : IsOpen K := (isOpen_Ioo.preimage hU).inter (isOpen_Ioo.preimage hV)
  cases b
  · have hop : IsOpen (K ∩ {z | u z < v z}) := hK.inter (isOpen_lt hU hV)
    apply interior_maximal (t := K ∩ {z | u z < v z}) _ hop
    · exact ⟨⟨hy0, hy1⟩, hd⟩
    · rintro z ⟨⟨h0, h1⟩, h⟩
      exact ⟨Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h1, h.le⟩
  · have hop : IsOpen (K ∩ {z | v z < u z}) := hK.inter (isOpen_lt hV hU)
    apply interior_maximal (t := K ∩ {z | v z < u z}) _ hop
    · exact ⟨⟨hy0, hy1⟩, hd⟩
    · rintro z ⟨⟨h0, h1⟩, h⟩
      exact ⟨Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h1, h.le⟩

/-- Within the interior of this mesh square, every marked edge lies
on its lower-left to upper-right diagonal. -/
private theorem marked_frontier_eq_diagonal {i j : Fin meshSize} {y : Ambient 2}
    (hy0 : y.ofLp 0 ∈ Ioo (meshAxis i) (meshAxis i + (Certificate.tau : ℝ)))
    (hy1 : y.ofLp 1 ∈ Ioo (meshAxis j) (meshAxis j + (Certificate.tau : ℝ)))
    {k : FacetIndex} (hy : y ∈ frontier (markedCell k)) :
    y.ofLp 1-y.ofLp 0 = meshAxis j-meshAxis i := by
  have h0 := cellCoordinate_strict hy0
  have h1 := cellCoordinate_strict hy1
  rcases k with ⟨i', j', b⟩ | k
  · change y ∈ frontier (triangleCell (i', j', b)) at hy
    have hmem : y ∈ triangleCell (i',j',b) := by
      have hc := frontier_subset_closure hy
      rwa [(triangleCell_closed _).closure_eq] at hc
    obtain rfl := index_eq_from_strict_cell h0 hmem.1
    obtain rfl := index_eq_from_strict_cell h1 hmem.2.1
    have he : cellCoordinate 0 i y = cellCoordinate 1 j y := by
      by_contra hne
      apply hy.2
      apply strict_triangle_mem_interior h0 h1 b
      cases b
      · exact lt_of_le_of_ne hmem.2.2 hne
      · exact lt_of_le_of_ne hmem.2.2 (fun h => hne h.symm)
    simp only [cellCoordinate_apply, meshCoordinate_apply] at he
    have hd : (y.ofLp 0 + (Certificate.c : ℝ)) / (Certificate.tau : ℝ) =
        (y.ofLp 1 + (Certificate.c : ℝ)) / (Certificate.tau : ℝ) + (i.val : ℝ)-j.val := by
      linarith only [he]
    have hmul := congrArg (fun t : ℝ => t * (Certificate.tau : ℝ)) hd
    simp only [sub_mul, add_mul, div_mul_cancel₀ _ tau_pos.ne'] at hmul
    rw [meshAxis_def, meshAxis_def]
    linarith only [hmul]
  · change y ∈ frontier (ringCell k) at hy
    have hmem : y ∈ ringCell k := by
      have hc := frontier_subset_closure hy
      rwa [(ringCell_closed _).closure_eq] at hc
    have hI := meshAxis_bounds i
    have hJ := meshAxis_bounds j
    rcases ringCell_off_center hmem with h | h | h | h
    all_goals
      exfalso
      simp only [xCoord, yCoord] at h
      linarith only [h, hI.1, hI.2, hJ.1, hJ.2, hy0.1, hy0.2, hy1.1, hy1.2]

/-- The literal marked-edge tube in a complete mesh square is bounded
by four side strips and one diagonal strip. -/
theorem planarMarkedStrip_area_meshSquare (i j : Fin meshSize) {r : ℝ} (hr : 0 ≤ r) :
    volume (meshSquare i j ∩ planarMarkedStrip r) ≤
      ENNReal.ofReal (7*r*(Certificate.tau : ℝ)) := by
  let a := meshAxis i
  let b := meshAxis j
  let τ := (Certificate.tau : ℝ)
  let strips := (sideFirst a b τ r ∪ sideSecond a b τ r) ∪ diagonalStrip a b τ ((3/2)*r)
  have hfirst : MeasurableSet (sideFirst a b τ r) :=
    (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  have hsecond : MeasurableSet (sideSecond a b τ r) :=
    (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  have hs : MeasurableSet strips := (hfirst.union hsecond).union (measurableSet_diagonalStrip _ _ _ _)
  have cover : meshSquare i j ∩ planarMarkedStrip r ⊆ xy ⁻¹' strips := by
    rintro x ⟨hx, hEdge⟩
    rcases mem_iUnion.mp hEdge with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨y, hy⟩
    have hdist := mem_ball.mp hy
    have hx0 : x.ofLp 0 ∈ Icc a (a+τ) := hx.1
    have hx1 : x.ofLp 1 ∈ Icc b (b+τ) := hx.2
    change xy x ∈ (sideFirst a b τ r ∪ sideSecond a b τ r) ∪ diagonalStrip _ _ _ _
    by_cases hs0 : xy x ∈ sideFirst a b τ r
    · exact Or.inl (Or.inl hs0)
    by_cases hs1 : xy x ∈ sideSecond a b τ r
    · exact Or.inl (Or.inr hs1)
    right
    have hx0l : a+r < x.ofLp 0 := lt_of_not_ge fun hh => hs0 (Or.inl ⟨⟨hx0.1, hh⟩, hx1⟩)
    have hx0r : x.ofLp 0 < a+τ-r := lt_of_not_ge fun hh => hs0 (Or.inr ⟨⟨hh, hx0.2⟩, hx1⟩)
    have hx1l : b+r < x.ofLp 1 := lt_of_not_ge fun hh => hs1 (Or.inl ⟨hx0, hx1.1, hh⟩)
    have hx1r : x.ofLp 1 < b+τ-r := lt_of_not_ge fun hh => hs1 (Or.inr ⟨hx0, hh, hx1.2⟩)
    have hd0 := abs_lt.mp ((coordinate_diff_le_dist x y 0).trans_lt hdist)
    have hd1 := abs_lt.mp ((coordinate_diff_le_dist x y 1).trans_lt hdist)
    have hy0 : (y : Ambient 2).ofLp 0 ∈ Ioo a (a+τ) :=
      ⟨by linarith only [hx0l, hd0.2], by linarith only [hx0r, hd0.1]⟩
    have hy1 : (y : Ambient 2).ofLp 1 ∈ Ioo b (b+τ) :=
      ⟨by linarith only [hx1l, hd1.2], by linarith only [hx1r, hd1.1]⟩
    have he : (y : Ambient 2).ofLp 1-(y : Ambient 2).ofLp 0 = b-a :=
      marked_frontier_eq_diagonal hy0 hy1 y.property
    have hd := (diagonal_diff_le_dist x y).trans_lt (mul_lt_mul_of_pos_left hdist (by norm_num : (0:ℝ)<3/2))
    rw [he] at hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    exact ⟨hx0, by change x.ofLp 0+(b-a)-(3/2)*r ≤ x.ofLp 1; linarith only [hl],
      by change x.ofLp 1 ≤ x.ofLp 0+(b-a)+(3/2)*r; linarith only [hu]⟩
  rw [show (7*r*(Certificate.tau : ℝ)) = (2*r*τ)+(2*r*τ)+(τ*(2*((3/2)*r))) by dsimp [τ]; ring]
  have hs₁ : 0 ≤ 2*r*τ := mul_nonneg (mul_nonneg (by norm_num) hr) tau_pos.le
  have hs₂ : 0 ≤ τ*(2*((3/2)*r)) := mul_nonneg tau_pos.le (by positivity)
  rw [ENNReal.ofReal_add (add_nonneg hs₁ hs₁) hs₂, ENNReal.ofReal_add hs₁ hs₁]
  calc
    _ ≤ volume (xy ⁻¹' strips) := measure_mono cover
    _ = volume strips := volume_preserving_xy.measure_preimage hs.nullMeasurableSet
    _ ≤ (volume (sideFirst a b τ r) + volume (sideSecond a b τ r)) +
        volume (diagonalStrip a b τ ((3/2)*r)) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by
      gcongr
      · exact volume_sideFirst a b tau_pos.le hr
      · exact volume_sideSecond a b tau_pos.le hr
      · exact (volume_diagonalStrip a b tau_pos.le).le


/-- Half-open representatives permit disjoint summation over complete
mesh squares. They have the same projected area as the closed squares. -/
noncomputable def meshTile (k : Fin meshSize × Fin meshSize) : Set (Ambient 2) :=
  {x | x.ofLp 0 ∈ Ico (meshAxis k.1) (meshAxis k.1 + (Certificate.tau : ℝ)) ∧
       x.ofLp 1 ∈ Ico (meshAxis k.2) (meshAxis k.2 + (Certificate.tau : ℝ))}

theorem meshTile_subset_meshSquare (k : Fin meshSize × Fin meshSize) :
    meshTile k ⊆ meshSquare k.1 k.2 :=
  fun _ hx => ⟨Ico_subset_Icc_self hx.1, Ico_subset_Icc_self hx.2⟩

theorem measurableSet_meshTile (k : Fin meshSize × Fin meshSize) : MeasurableSet (meshTile k) :=
  volume_preserving_xy.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_meshTile (k : Fin meshSize × Fin meshSize) :
    volume (meshTile k) = ENNReal.ofReal ((Certificate.tau : ℝ)^2) := by
  change volume (xy ⁻¹' (Ico _ _ ×ˢ Ico _ _)) = _
  rw [volume_preserving_xy.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp only [add_sub_cancel_left, pow_two, ENNReal.ofReal_mul tau_pos.le]

private theorem tile_axis_index_eq {i j : Fin meshSize} {x : ℝ}
    (hi : x ∈ Ico (meshAxis i) (meshAxis i + (Certificate.tau : ℝ)))
    (hj : x ∈ Ico (meshAxis j) (meshAxis j + (Certificate.tau : ℝ))) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · have hc : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast lt
    have hmul := mul_le_mul_of_nonneg_right hc tau_pos.le
    simp only [meshAxis_def] at hi hj
    rw [add_mul, one_mul] at hmul
    linarith only [hi.2, hj.1, hmul]
  · exact eq
  · have hc : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast gt
    have hmul := mul_le_mul_of_nonneg_right hc tau_pos.le
    simp only [meshAxis_def] at hi hj
    rw [add_mul, one_mul] at hmul
    linarith only [hj.2, hi.1, hmul]

theorem pairwise_disjoint_meshTile :
    Pairwise (fun i j => Disjoint (meshTile i) (meshTile j)) := by
  intro i j hn
  apply disjoint_left.mpr
  intro x hi hj
  exact hn (Prod.ext (tile_axis_index_eq hi.1 hj.1) (tile_axis_index_eq hi.2 hj.2))

/-- The projected core `C_-` used in the post-site Rellich comparison. -/
noncomputable def projectedCore : Set (Ambient 2) :=
  {x | x.ofLp 0 ∈ Icc (-(Certificate.d : ℝ)) (Certificate.d : ℝ) ∧
       x.ofLp 1 ∈ Icc (-(Certificate.d : ℝ)) (Certificate.d : ℝ)}

theorem measurableSet_projectedCore : MeasurableSet projectedCore :=
  volume_preserving_xy.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_projectedCore : volume projectedCore ≤ ENNReal.ofReal (1/4 : ℝ) := by
  change volume (xy ⁻¹' (Icc _ _ ×ˢ Icc _ _)) ≤ _
  rw [volume_preserving_xy.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (show 0 ≤ (Certificate.d : ℝ) - -(Certificate.d : ℝ) by
    norm_num [Certificate.d, Certificate.a, Certificate.w])]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Certificate.d, Certificate.a, Certificate.w]

/-- A complete mesh square meeting the deep gate lies in `C_-`. -/
theorem meshSquare_subset_core_of_deep_gate {i j : Fin meshSize} {x : Ambient 2}
    (hx : x ∈ meshSquare i j)
    (hDeep : ∀ k : Fin 2, |x.ofLp k| ≤ (Certificate.a : ℝ) - 2*(Certificate.eta : ℝ)) :
    meshSquare i j ⊆ projectedCore := by
  intro y hy
  have margin : (Certificate.a : ℝ) - 2*(Certificate.eta : ℝ) + (Certificate.tau : ℝ) ≤
      (Certificate.d : ℝ) := by
    norm_num [Certificate.a, Certificate.eta, Certificate.tau, Certificate.eps,
      Certificate.delta, Certificate.d, Certificate.w]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [(abs_le.mp (hDeep 0)).1, hx.1.2, hy.1.1, margin]
  · linarith only [(abs_le.mp (hDeep 0)).2, hx.1.1, hy.1.2, margin]
  · linarith only [(abs_le.mp (hDeep 1)).1, hx.2.2, hy.2.1, margin]
  · linarith only [(abs_le.mp (hDeep 1)).2, hx.2.1, hy.2.2, margin]

end ABG4.PhysicalEdgeStrip
