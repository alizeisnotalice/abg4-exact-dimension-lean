module

public import ABG4.R42QuarterParentOrbits
public import ABG4.R42QuarterParentBudget

@[expose] public section
namespace ABG4.R42QuarterParent

open ABG4.DyadicInterval ABG4.FixedR42RowCache ABG4.FixedR42Inputs ABG4.ModalPartialJet
  ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay
  ABG4.IntegerRectSlabs ABG4.FixedR42ParentGraph ABG4.FixedR42Cell ABG4.FixedR42Parent
  ABG4.FixedR42EntropyBudget ABG4.R42MixedQuadrature ABG4.R42QuarterSlope Set Finset

open scoped ContDiff BigOperators

noncomputable section

set_option maxRecDepth 4096

/-- Only representative cells require the exact computational fourth checker.
Across all actual torus edges we retain the literal integer overlap guards. -/
structure ParentGuards where
  candidate : ParentIndex → Candidate
  boxes : ParentIndex → Fixed precision × Fixed precision
  index : ∀ r, Canonical r → (candidate r).cell.i = r.1 ∧ (candidate r).cell.j = r.2
  checked : ∀ r, Canonical r → CheckedCell (candidate r) (boxes r)
  horizontal : ∀ i < 128, ∀ j < 128,
    ShareGuard (candidate (representative (i,j))) (candidate (representative (i,(j+1)%128)))
  verticalEdge : ∀ i < 128, ∀ j < 128,
    ShareGuard (candidate (representative (i,j))) (candidate (representative ((i+1)%128,j)))

def actualCandidate (P : ParentGuards) (i j : ℕ) := P.candidate (representative (i,j))

private theorem transformed_mem_cell (P : ParentGuards) {i j : ℕ} (hi : i < 128) (hj : j < 128)
    {q : Phase} (hq : q ∈ parentTile i j) :
    transformPhase (i,j) q ∈ parentCell (actualCandidate P i j).cell := by
  have h := P.index _ (representative_canonical (p := (i,j)) hi hj)
  simpa only [actualCandidate,parentCell,parentTile,h.1,h.2] using
    transformPhase_mem_tile (p := (i,j)) hi hj hq

/-- The real slab belongs to its literal target tile, despite only running
the interval checker on the representative. -/
theorem actualSlab (P : ParentGuards) {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    let c := actualCandidate P i j
    Slab (parentTile i j) (q48 c.cell.lo) (q48 c.cell.hi)
      (((parentRaw c eZ).lo : ℝ)/(denom precision : ℝ)) := by
  let c := actualCandidate P i j
  have hc : CheckedCell c (P.boxes (representative (i,j))) :=
    P.checked _ (representative_canonical (p := (i,j)) hi hj)
  have h := parentSlab c hc.data hc.geometry
  refine ⟨h.width,h.slope_pos,?_,?_,?_⟩
  · intro q hq
    simpa only [transformPhase_G] using h.lower _ (transformed_mem_cell P hi hj hq)
  · intro q hq
    simpa only [transformPhase_G] using h.upper _ (transformed_mem_cell P hi hj hq)
  · intro q hq z hz
    simpa only [transformPhase_vertical] using h.slope _ (transformed_mem_cell P hi hj hq) z hz

private def side : ℝ := 2*(2*radius)

private theorem side_pos : 0 < side := by unfold side; linarith [radius_pos]

private theorem side_period : side*128 = 2*Real.pi := by unfold side radius; ring

private theorem rect_eq_tile (i j : ℕ) : rect side (j,i) = parentTile i j := by
  ext q
  have coord (k : ℕ) (x : ℝ) :
      x/side ∈ Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ)+1) ↔ x ∈ tile (2*radius) k := by
    simp only [Set.mem_Icc,tile,cut,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
      le_div_iff₀ side_pos,div_le_iff₀ side_pos]
    rw [mul_comm (k:ℝ),mul_comm ((k:ℝ)+1)]
    rfl
  exact and_congr (coord j q.1) (coord i q.2)

private theorem mirror_mem_rect {u : Site} {q : Phase} (hq : q ∈ rect side u) :
    mirrorPhase q ∈ rect side (127-u.1,127-u.2) := by
  have hPi : (2*Real.pi)/side = 128 := by
    rw [← side_period,mul_div_cancel_left₀ _ side_pos.ne']
  rcases hq with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
  change ((2*Real.pi-q.1)/side) ∈ Icc ((127-u.1 : ℤ) : ℝ) (((127-u.1 : ℤ) : ℝ)+1) ∧
    ((2*Real.pi-q.2)/side) ∈ Icc ((127-u.2 : ℤ) : ℝ) (((127-u.2 : ℤ) : ℝ)+1)
  simp only [Set.mem_Icc,Int.cast_sub,Int.cast_ofNat,sub_div,hPi]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem wrap_reflect (i : ℤ) : wrap (127-i) = 127-wrap i := by
  have h : i = (wrap i : ℤ) + (i/128)*128 := by rw [wrap_cast]; omega
  calc
    wrap (127-i) = wrap ((127-(wrap i : ℤ))+ (-(i/128))*128) := by congr 1; omega
    _ = wrap (127-(wrap i : ℤ)) := wrap_shift _ _
    _ = 127-wrap i := by
      have h := wrap_lt i
      have he : ((127-wrap i : ℕ) : ℤ) = 127-(wrap i : ℤ) := by
        rw [Int.natCast_sub (by omega : wrap i ≤ 127)]
        rfl
      rw [← he]
      exact wrap_nat _ (by omega)

private def siteCandidate (P : ParentGuards) (u : Site) : Candidate :=
  actualCandidate P (wrap u.2) (wrap u.1)

private theorem siteCandidate_swap (P : ParentGuards) (u : Site) :
    siteCandidate P u.swap = siteCandidate P u := by
  unfold siteCandidate actualCandidate
  exact congrArg P.candidate (representative_swap (wrap u.2,wrap u.1))

private theorem siteCandidate_mirror (P : ParentGuards) (u : Site) :
    siteCandidate P (127-u.1,127-u.2) = siteCandidate P u := by
  simp only [siteCandidate,actualCandidate,wrap_reflect]
  exact congrArg P.candidate
    (representative_reflect (p := (wrap u.2,wrap u.1)) (wrap_lt _) (wrap_lt _))

private theorem periodicSlab (P : ParentGuards) (u : Site) :
    let c := siteCandidate P u
    Slab (rect side u) (q48 c.cell.lo) (q48 c.cell.hi)
      (((parentRaw c eZ).lo : ℝ)/(denom precision : ℝ)) := by
  have h := actualSlab P (wrap_lt u.2) (wrap_lt u.1)
  rw [← rect_eq_tile] at h
  let ix := u.1/128
  let iy := u.2/128
  have hu : siteShift 128 u (-ix) (-iy) = ((wrap u.1 : ℤ),(wrap u.2 : ℤ)) := by
    ext
    · change u.1 + -ix*128 = (wrap u.1 : ℤ)
      rw [wrap_cast]
      dsimp [ix]
      omega
    · change u.2 + -iy*128 = (wrap u.2 : ℤ)
      rw [wrap_cast]
      dsimp [iy]
      omega
  have hq (q : Phase) (hq : q ∈ rect side u) :
      phaseShift q (-ix) (-iy) ∈ rect side ((wrap u.1 : ℤ),(wrap u.2 : ℤ)) := by
    have hp := phaseShift_mem_rect side_pos.ne' (N := 128) side_period hq (-ix) (-iy)
    rwa [hu] at hp
  refine ⟨h.width,h.slope_pos,?_,?_,?_⟩
  · intro q hq'
    simpa only [phaseShift,G_translate,siteCandidate] using h.lower _ (hq q hq')
  · intro q hq'
    simpa only [phaseShift,G_translate,siteCandidate] using h.upper _ (hq q hq')
  · intro q hq' z hz
    simpa only [phaseShift,vertical_translate,siteCandidate] using h.slope _ (hq q hq') z hz

/-- The branch has the exact original positive-height root, the full torus
periodicity, both reflections, and the original brackets on all closed tiles. -/
structure SelectedGraph (P : ParentGuards) (T : Phase → ℝ) : Prop where
  smooth : ContDiff ℝ 4 T
  pos : ∀ q, 0 < T q
  zero : ∀ q, G q (T q) = 0
  vertical_pos : ∀ q, 0 < vertical q (T q)
  periodic : ∀ q i j, T (phaseShift q i j) = T q
  mirror : ∀ q, T (mirrorPhase q) = T q
  swap : ∀ q, T (swapPhase q) = T q
  bracket : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
    let c := actualCandidate P i j
    T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)

theorem periodic_quarter_parent_graph (P : ParentGuards) : ∃ T, SelectedGraph P T := by
  let L (u : Site) : ℝ := q48 (siteCandidate P u).cell.lo
  let U (u : Site) : ℝ := q48 (siteCandidate P u).cell.hi
  have overlap (a b : Candidate) (h : ShareGuard a b) :
      ((Icc (q48 a.cell.lo : ℝ) (q48 a.cell.hi)) ∩
        (Icc (q48 b.cell.lo : ℝ) (q48 b.cell.hi))).Nonempty := by
    have hm := q48_strictMono.monotone
    exact ⟨q48 (max a.cell.lo b.cell.lo),
      ⟨hm (le_max_left _ _),hm (h.trans (min_le_left _ _))⟩,
      ⟨hm (le_max_right _ _),hm (h.trans (min_le_right _ _))⟩⟩
  have edges : FaceAdjacent L U := by
    intro x y
    constructor
    · simpa only [Share,L,U,siteCandidate,actualCandidate,wrap_succ] using
        overlap _ _ (P.horizontal (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
    · simpa only [Share,L,U,siteCandidate,actualCandidate,wrap_succ] using
        overlap _ _ (P.verticalEdge (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
  have hlo (u : Site) (x y : ℤ) : L (siteShift 128 u x y) = L u := by
    simp only [L,siteCandidate,siteShift,Nat.cast_ofNat,wrap_shift]
  have hhi (u : Site) (x y : ℤ) : U (siteShift 128 u x y) = U u := by
    simp only [U,siteCandidate,siteShift,Nat.cast_ofNat,wrap_shift]
  obtain ⟨T,hT,hPer,hB⟩ := periodic_rect_graph side_pos.ne' (N := 128) side_period
    (periodicSlab P) edges hlo hhi
  have cover (q : Phase) : ∃ u, q ∈ rect side u := by
    have hq : q ∈ ⋃ u, rect side u := by rw [rect_cover]; exact mem_univ q
    exact mem_iUnion.mp hq
  have hzero (q : Phase) : G q (T q) = 0 := by
    obtain ⟨u,hu⟩ := cover q
    exact (hB u q hu).2.1
  have hVert (q : Phase) : 0 < vertical q (T q) := by
    obtain ⟨u,hu⟩ := cover q
    exact (periodicSlab P u).slope_pos.trans_le (hB u q hu).2.2
  have hPos (q : Phase) : 0 < T q := by
    obtain ⟨u,hu⟩ := cover q
    have h := (P.checked _ (representative_canonical
      (p := (wrap u.2,wrap u.1)) (wrap_lt _) (wrap_lt _))).geometry.1
    have hL : 0 < L u := by
      simpa only [L,siteCandidate,actualCandidate,q48,Int.cast_zero,zero_div,Rat.cast_zero] using
        q48_strictMono h
    exact hL.trans (hB u q hu).1.1
  refine ⟨T,root_smooth_four hT.continuous hzero hVert,hPos,hzero,hVert,hPer,?_,?_,?_⟩
  · intro q
    obtain ⟨u,hu⟩ := cover q
    have ht := Ioo_subset_Icc_self (hB u q hu).1
    have hM := Ioo_subset_Icc_self (hB (127-u.1,127-u.2) (mirrorPhase q) (mirror_mem_rect hu)).1
    have heL : L (127-u.1,127-u.2) = L u := by simp only [L,siteCandidate_mirror]
    have heU : U (127-u.1,127-u.2) = U u := by simp only [U,siteCandidate_mirror]
    change T (mirrorPhase q) ∈ Icc (L (127-u.1,127-u.2)) (U (127-u.1,127-u.2)) at hM
    rw [heL,heU] at hM
    exact root_eq_mirror_of_shared_slab (periodicSlab P u) hzero hu ht hM
  · intro q
    obtain ⟨u,hu⟩ := cover q
    have ht := Ioo_subset_Icc_self (hB u q hu).1
    have hy : swapPhase q ∈ rect side u.swap := ⟨hu.2,hu.1⟩
    have hS := Ioo_subset_Icc_self (hB u.swap (swapPhase q) hy).1
    have heL : L u.swap = L u := by simp only [L,siteCandidate_swap]
    have heU : U u.swap = U u := by simp only [U,siteCandidate_swap]
    change T (swapPhase q) ∈ Icc (L u.swap) (U u.swap) at hS
    rw [heL,heU] at hS
    apply ((periodicSlab P u).mono hu).injOn hS ht
    rw [← G_swapPhase q (T (swapPhase q)),hzero,hzero]
  · intro i hi j hj q hq
    have hRect : q ∈ rect side ((j : ℤ),(i : ℤ)) := by rwa [rect_eq_tile]
    have h := Ioo_subset_Icc_self (hB _ q hRect).1
    simpa only [L,U,siteCandidate,wrap_nat i hi,wrap_nat j hj] using h

/-- A certified eighth-unit vertical floor on the representatives supplies
the same floor on the entire real graph via the periodic slabs. -/
theorem vertical_one_eighth {P : ParentGuards} {T : Phase → ℝ} (hT : SelectedGraph P T)
    (hfloor : ∀ r, Canonical r → (denom precision : ℤ) ≤ 8*(parentRaw (P.candidate r) eZ).lo)
    (q : Phase) : (1/8:ℝ) ≤ vertical q (T q) := by
  have hCover : q ∈ ⋃ u, rect side u := by rw [rect_cover]; exact mem_univ q
  obtain ⟨u,hu⟩ := mem_iUnion.mp hCover
  let r := representative (wrap u.2,wrap u.1)
  have hBound := hfloor r (representative_canonical (wrap_lt u.2) (wrap_lt u.1))
  have hB : (denom precision : ℝ) ≤ 8*((parentRaw (P.candidate r) eZ).lo : ℝ) := by
    exact_mod_cast hBound
  have hSlope : (1/8:ℝ) ≤ ((parentRaw (siteCandidate P u) eZ).lo : ℝ)/(denom precision : ℝ) := by
    apply (le_div_iff₀ (denom_real_pos precision)).2
    change (1/8:ℝ)*(denom precision : ℝ) ≤ ((parentRaw (P.candidate r) eZ).lo : ℝ)
    linarith only [hB]
  -- Periodicity reduces the location of this point to its fundamental tile.
  let ix := u.1/128
  let iy := u.2/128
  let q' := phaseShift q (-ix) (-iy)
  have hv : siteShift 128 u (-ix) (-iy) = ((wrap u.1 : ℤ),(wrap u.2 : ℤ)) := by
    ext
    · change u.1 + -ix*128 = (wrap u.1 : ℤ)
      rw [wrap_cast]
      dsimp [ix]
      omega
    · change u.2 + -iy*128 = (wrap u.2 : ℤ)
      rw [wrap_cast]
      dsimp [iy]
      omega
  have hQ := phaseShift_mem_rect side_pos.ne' (N := 128) side_period hu (-ix) (-iy)
  rw [hv,rect_eq_tile] at hQ
  have hTQ := hT.bracket _ (wrap_lt u.2) _ (wrap_lt u.1) q' hQ
  rw [hT.periodic] at hTQ
  exact hSlope.trans ((periodicSlab P u).slope q hu _ hTQ)

private theorem H_swap {P : ParentGuards} {T : Phase → ℝ} (hT : SelectedGraph P T) (q : Phase) :
    H T (swapPhase q) = H T q := by
  simp only [H,hT.swap,Q,vertical_swapPhase,phaseU_swapPhase,phaseV_swapPhase]
  congr 1
  ring

def FourthBounds (W : Fixed precision × Fixed precision) (T : Phase → ℝ) (q : Phase) : Prop :=
  W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
  W.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2)

private theorem fourthBounds_unmirror {P : ParentGuards} {T : Phase → ℝ}
    (hT : SelectedGraph P T) {q : Phase} {W} (h : FourthBounds W T (mirrorPhase q)) :
    FourthBounds W T q := by
  obtain ⟨hu,hv⟩ := fourth_mirrorPhase hT.mirror q
  simpa only [FourthBounds,hu,hv] using h

private theorem fourthBounds_unswap {P : ParentGuards} {T : Phase → ℝ}
    (hT : SelectedGraph P T) {q : Phase} {W} (h : FourthBounds W T (swapPhase q)) :
    FourthBounds W.swap T q := by
  have hu : (fun x => H T (x,q.1)) = fun x => H T (q.1,x) :=
    funext fun x => H_swap hT (q.1,x)
  have hv : (fun y => H T (q.2,y)) = fun y => H T (y,q.2) :=
    funext fun y => H_swap hT (y,q.2)
  obtain ⟨h1,h2⟩ := h
  change W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.1)) q.2) at h1
  change W.2.Has (iteratedDeriv 4 (fun y => H T (q.2,y)) q.1) at h2
  rw [hu] at h1
  rw [hv] at h2
  exact ⟨h2,h1⟩

def actualBoxes (P : ParentGuards) (p : ParentIndex) : Fixed precision × Fixed precision :=
  if repSwapped p then (P.boxes (representative p)).swap else P.boxes (representative p)

theorem absMax_actualBoxes (P : ParentGuards) (p : ParentIndex) :
    absMax (actualBoxes P p).1 + absMax (actualBoxes P p).2 =
      absMax (P.boxes (representative p)).1 + absMax (P.boxes (representative p)).2 := by
  unfold actualBoxes
  split
  · exact add_comm _ _
  · rfl

theorem actual_fourth {P : ParentGuards} {T : Phase → ℝ} (hT : SelectedGraph P T)
    {i j : ℕ} (hi : i < 128) (hj : j < 128) {q : Phase} (hq : q ∈ parentTile i j) :
    FourthBounds (actualBoxes P (i,j)) T q := by
  let r := (i,j)
  let c := actualCandidate P i j
  let W := P.boxes (representative r)
  have hb : T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi) := hT.bracket i hi j hj q hq
  have hEq : T (transformPhase r q) = T q := by
    unfold transformPhase
    split <;> split <;> simp only [hT.swap,hT.mirror]
  have hW : FourthBounds W T (transformPhase r q) :=
    ((P.checked _ (representative_canonical (p := r) hi hj)).real_bounds
      (hT.smooth.of_le (by norm_num)) hT.zero (transformed_mem_cell P hi hj hq)
      (hEq ▸ hb)).2
  change FourthBounds (actualBoxes P r) T q
  unfold actualBoxes repSwapped
  by_cases hm : r.1+r.2 ≤ 127
  · by_cases hs : (foldMirror r).1 ≤ (foldMirror r).2
    · simpa only [transformPhase,ite_eq_left hm,ite_eq_left hs,ite_eq_right (not_lt_of_ge hs)] using hW
    · simp only [transformPhase,ite_eq_left hm,ite_eq_right hs] at hW
      simpa only [ite_eq_left (lt_of_not_ge hs)] using fourthBounds_unswap hT hW
  · by_cases hs : (foldMirror r).1 ≤ (foldMirror r).2
    · simp only [transformPhase,ite_eq_right hm,ite_eq_left hs] at hW
      simpa only [ite_eq_right (not_lt_of_ge hs)] using fourthBounds_unmirror hT hW
    · simp only [transformPhase,ite_eq_right hm,ite_eq_right hs] at hW
      simpa only [ite_eq_left (lt_of_not_ge hs)] using
        fourthBounds_unmirror hT (fourthBounds_unswap hT hW)

/-- Integer pure-fourth budget weighted by actual orbit cardinalities. -/
def FourthBudget (P : ParentGuards) : Prop :=
    (∑ r ∈ quarterParents, ((parentOrbit r).card : ℤ) *
      (absMax (P.boxes r).1+absMax (P.boxes r).2)) ≤ (2900 : ℤ)*128^2*denom precision

theorem entropy_of_quarter_parent_graph {P : ParentGuards} {T : Phase → ℝ}
    (hT : SelectedGraph P T)
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7) (hfour : FourthBudget P) :
    periodMean T < -(3549/1000000 : ℝ) := by
  let D : ℝ := denom precision
  have hD : 0 < D := denom_real_pos precision
  let B (x y : ℕ) := actualBoxes P (y,x)
  let Mx (x y : ℕ) : ℝ := (absMax (B x y).1 : ℝ)/D
  let My (x y : ℕ) : ℝ := (absMax (B x y).2 : ℝ)/D
  apply lt_of_le_of_lt _ quarter_parent_2900_margin
  refine periodMean_le_with_parent_fourth_mean hT.smooth hT.vertical_pos hT.periodic Mx My ?_ hm
    (by norm_num : (0:ℝ) ≤ 2900) ?_
  · intro x hx y hy u hu v hv
    have hq : (u,v) ∈ parentTile y x := ⟨hu,hv⟩
    have h := actual_fourth hT hy hx hq
    exact ⟨(le_div_iff₀ hD).2 (absMax_scaled h.1),(le_div_iff₀ hD).2 (absMax_scaled h.2)⟩
  · have hfull : (∑ i ∈ range 128, ∑ j ∈ range 128, (absMax (B i j).1+absMax (B i j).2)) ≤
        (2900 : ℤ)*128^2*denom precision := by
      rw [sum_comm (s := range 128) (t := range 128)]
      simp only [B,absMax_actualBoxes]
      rw [sum_representatives (fun r => absMax (P.boxes r).1+absMax (P.boxes r).2)]
      exact hfour
    have hfullR : ((∑ i ∈ range 128, ∑ j ∈ range 128,
        (absMax (B i j).1+absMax (B i j).2) : ℤ) : ℝ) ≤ (2900 : ℝ)*128^2*D := by
      dsimp only [D]
      exact_mod_cast hfull
    simp only [Mx,My,← add_div,← sum_div]
    simp only [Int.cast_sum,Int.cast_add] at hfullR
    rw [div_div,mul_comm D]
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using hfullR)

#print axioms periodic_quarter_parent_graph
#print axioms vertical_one_eighth
#print axioms actual_fourth
#print axioms entropy_of_quarter_parent_graph

end

end ABG4.R42QuarterParent
