module

public import ABG4.FixedR42ParentBatch
public import ABG4.FixedR42ParentGraph

@[expose] public section
namespace ABG4.FixedR42Parent

open ABG4.DyadicInterval ABG4.FixedR42RowCache ABG4.FixedR42Inputs ABG4.ModalPartialJet
  ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay
  ABG4.IntegerRectSlabs ABG4.FixedR42ParentGraph ABG4.FixedR42Cell
  ABG4.FixedR42EntropyBudget ABG4.R42MixedQuadrature Set Finset

open scoped ContDiff BigOperators

noncomputable section

/-- Central reflection of the closed fundamental phase square. -/
def mirrorPhase (q : Phase) : Phase := (2 * Real.pi - q.1, 2 * Real.pi - q.2)

@[simp] theorem mirrorPhase_mirrorPhase (q : Phase) : mirrorPhase (mirrorPhase q) = q := by
  rcases q with ⟨x,y⟩
  simp [mirrorPhase]

@[simp] theorem G_mirrorPhase (q : Phase) (z : ℝ) : G (mirrorPhase q) z = G q z := by
  have h := G_translate (-q.1,-q.2) z 1 1
  have he : ((-q.1 + (1:ℤ) * (2*Real.pi), -q.2 + (1:ℤ) * (2*Real.pi)) : Phase) = mirrorPhase q := by
    simp only [mirrorPhase, Int.cast_one, one_mul, neg_add_eq_sub]
  rw [he] at h
  rw [h]
  unfold G
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  simp only [phaseMode, mul_neg, ← neg_add, Real.cos_neg]

@[simp] theorem vertical_mirrorPhase (q : Phase) (z : ℝ) :
    vertical (mirrorPhase q) z = vertical q z := by
  rw [← (vertical_deriv _ _).deriv, ← (vertical_deriv _ _).deriv]
  exact congrArg (fun f : ℝ → ℝ => deriv f z) (funext (G_mirrorPhase q))

private theorem phaseU_hasDerivAt (x y z : ℝ) :
    HasDerivAt (fun s => G (s,y) z) (phaseU (x,y) z) x := by
  have h := raw_deriv zero (hasDerivAt_id x) (hasDerivAt_const x y) (hasDerivAt_const x z)
  simpa only [raw_zero, id_eq, one_mul, mul_one, mul_zero, add_zero,
    show zero.upU = eU by rfl, (raw_first_coordinates (x,y) z).2.1] using h

private theorem phaseV_hasDerivAt (x y z : ℝ) :
    HasDerivAt (fun s => G (x,s) z) (phaseV (x,y) z) y := by
  have h := raw_deriv zero (hasDerivAt_const y x) (hasDerivAt_id y) (hasDerivAt_const y z)
  simpa only [raw_zero, id_eq, one_mul, mul_one, mul_zero, zero_add, add_zero,
    show zero.upV = eV by rfl, (raw_first_coordinates (x,y) z).2.2] using h

@[simp] theorem phaseU_mirrorPhase (q : Phase) (z : ℝ) :
    phaseU (mirrorPhase q) z = -phaseU q z := by
  rcases q with ⟨x,y⟩
  let τ : ℝ := 2 * Real.pi
  have h := (phaseU_hasDerivAt (τ-x) (τ-y) z).comp x ((hasDerivAt_id x).const_sub τ)
  have he : (fun s : ℝ => G (τ-s, τ-y) z) = fun s => G (s,y) z :=
    funext fun s => G_mirrorPhase (s,y) z
  have h' : HasDerivAt (fun s : ℝ => G (s,y) z) (-phaseU (τ-x,τ-y) z) x := by
    rw [← he]
    simpa [Function.comp_def] using h
  change phaseU (τ-x,τ-y) z = _
  linarith only [h'.unique (phaseU_hasDerivAt x y z)]

@[simp] theorem phaseV_mirrorPhase (q : Phase) (z : ℝ) :
    phaseV (mirrorPhase q) z = -phaseV q z := by
  rcases q with ⟨x,y⟩
  let τ : ℝ := 2 * Real.pi
  have h := (phaseV_hasDerivAt (τ-x) (τ-y) z).comp y ((hasDerivAt_id y).const_sub τ)
  have he : (fun s : ℝ => G (τ-x, τ-s) z) = fun s => G (x,s) z :=
    funext fun s => G_mirrorPhase (x,s) z
  have h' : HasDerivAt (fun s : ℝ => G (x,s) z) (-phaseV (τ-x,τ-y) z) y := by
    rw [← he]
    simpa [Function.comp_def] using h
  change phaseV (τ-x,τ-y) z = _
  linarith only [h'.unique (phaseV_hasDerivAt x y z)]

@[simp] theorem Q_mirrorPhase (q : Phase) (z : ℝ) : Q (mirrorPhase q) z = Q q z := by
  simp only [Q, vertical_mirrorPhase, phaseU_mirrorPhase, phaseV_mirrorPhase]
  ring

theorem slopeSq_mirrorPhase (q : Phase) (z : ℝ) :
    ((phaseU (mirrorPhase q) z-phaseV (mirrorPhase q) z/2)^2+
      (3/4)*phaseV (mirrorPhase q) z^2)/(vertical (mirrorPhase q) z)^2 =
    ((phaseU q z-phaseV q z/2)^2+(3/4)*phaseV q z^2)/(vertical q z)^2 := by
  simp only [vertical_mirrorPhase, phaseU_mirrorPhase, phaseV_mirrorPhase]
  congr 1
  ring

theorem H_mirrorPhase {T : Phase → ℝ} (hT : ∀ q, T (mirrorPhase q) = T q) (q : Phase) :
    H T (mirrorPhase q) = H T q := by
  simp only [H, hT, Q_mirrorPhase, vertical_mirrorPhase]

/-- A checked slab also certifies the centrally reflected rectangle. -/
theorem mirror_parent_slab {C : Set Phase} {lo hi d : ℝ} (h : Slab C lo hi d) :
    Slab (mirrorPhase ⁻¹' C) lo hi d := by
  refine ⟨h.width, h.slope_pos, ?_, ?_, ?_⟩
  · intro q hq
    simpa only [G_mirrorPhase] using h.lower (mirrorPhase q) hq
  · intro q hq
    simpa only [G_mirrorPhase] using h.upper (mirrorPhase q) hq
  · intro q hq z hz
    simpa only [vertical_mirrorPhase] using h.slope (mirrorPhase q) hq z hz

/-- The mirror of parent tile `i` has index `127-i`, including both endpoints. -/
theorem mirror_mem_parent_tile {i : ℕ} (hi : i < 128) {x : ℝ}
    (hx : x ∈ tile (2 * radius) i) : 2 * Real.pi - x ∈ tile (2 * radius) (127 - i) := by
  have hi' : i ≤ 127 := by omega
  have hFloat : (2 * (2 * radius)) * 128 = 2 * Real.pi := by unfold radius; ring
  simp only [tile, cut, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi', Nat.cast_ofNat, Set.mem_Icc] at hx ⊢
  constructor <;> linarith only [hFloat, hx.1, hx.2]

/-- Pure fourth derivatives do not acquire a sign under the central reflection. -/
theorem fourth_mirrorPhase {T : Phase → ℝ} (hT : ∀ q, T (mirrorPhase q) = T q) (q : Phase) :
    iteratedDeriv 4 (fun x => H T (x,(mirrorPhase q).2)) (mirrorPhase q).1 =
      iteratedDeriv 4 (fun x => H T (x,q.2)) q.1 ∧
    iteratedDeriv 4 (fun y => H T ((mirrorPhase q).1,y)) (mirrorPhase q).2 =
      iteratedDeriv 4 (fun y => H T (q.1,y)) q.2 := by
  let τ : ℝ := 2*Real.pi
  have hu : (fun s : ℝ => H T (τ-s,τ-q.2)) = fun s => H T (s,q.2) :=
    funext fun s => H_mirrorPhase hT (s,q.2)
  have hv : (fun s : ℝ => H T (τ-q.1,τ-s)) = fun s => H T (q.1,s) :=
    funext fun s => H_mirrorPhase hT (q.1,s)
  have h₁ := congrFun (iteratedDeriv_comp_const_sub (n := 4)
    (f := fun s : ℝ => H T (s,τ-q.2)) (s := τ)) q.1
  have h₂ := congrFun (iteratedDeriv_comp_const_sub (n := 4)
    (f := fun s : ℝ => H T (τ-q.1,s)) (s := τ)) q.2
  rw [hu] at h₁
  rw [hv] at h₂
  constructor
  · simpa [mirrorPhase, τ, show (-1 : ℝ)^4 = 1 by norm_num] using h₁.symm
  · simpa [mirrorPhase, τ, show (-1 : ℝ)^4 = 1 by norm_num] using h₂.symm

/-- The two selected heights coincide whenever they lie in the same certified
slab, using strict vertical monotonicity of the real potential. -/
theorem root_eq_mirror_of_shared_slab {T : Phase → ℝ} {C : Set Phase} {lo hi d : ℝ}
    (h : Slab C lo hi d) (hz : ∀ q, G q (T q) = 0) {q : Phase} (hq : q ∈ C)
    (ht : T q ∈ Icc lo hi) (hm : T (mirrorPhase q) ∈ Icc lo hi) :
    T (mirrorPhase q) = T q := by
  apply (h.mono hq).injOn hm ht
  rw [← G_mirrorPhase q (T (mirrorPhase q)), hz, hz]

/-- For a reflection-invariant selected graph, the same exact fourth intervals
hold on the reflected rectangle. The vertical derivative remains positive. -/
theorem CheckedCell.real_bounds_mirror {c : Candidate} {W : Fixed precision × Fixed precision}
    (h : CheckedCell c W) {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hz : ∀ q, G q (T q) = 0) (hMirror : ∀ q, T (mirrorPhase q) = T q)
    {q : Phase} (hq : mirrorPhase q ∈ parentCell c.cell)
    (ht : T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) :
    0 < vertical q (T q) ∧
    W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
    W.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) := by
  obtain ⟨hu,hv⟩ := fourth_mirrorPhase hMirror q
  simpa only [hMirror, vertical_mirrorPhase, hu, hv] using
    h.real_bounds hT hz hq (hMirror q ▸ ht)

/-- Analytic row ownership for a mirrored 128-square certificate. -/
def foldParentRow (i j : ℕ) : ℕ × ℕ :=
  if i < 64 then (i,j) else (127-i,127-j)

theorem foldParentRow_bounds {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    (foldParentRow i j).1 < 64 ∧ (foldParentRow i j).2 < 128 := by
  by_cases h : i < 64
  · simpa [foldParentRow, h] using (And.intro h hj)
  · simp only [foldParentRow, ite_eq_right h]
    omega

/-- A half-row integral budget is sufficient when both reconstructed tiles
carry the same integer upper endpoints. -/
theorem sum_foldParentRow (B : ℕ → ℕ → ℤ) :
    (∑ i ∈ Finset.range 128, ∑ j ∈ Finset.range 128,
      B (foldParentRow i j).1 (foldParentRow i j).2) =
      2 * (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 128, B i j) := by
  classical
  rw [show (128 : ℕ) = 64 + 64 by decide, Finset.sum_range_add]
  have h₁ : (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 128,
      B (foldParentRow i j).1 (foldParentRow i j).2) =
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 128, B i j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [foldParentRow, hi']
  have h₂ : (∑ x ∈ Finset.range 64, ∑ j ∈ Finset.range 128,
      B (foldParentRow (64+x) j).1 (foldParentRow (64+x) j).2) =
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 128, B i j := by
    calc
      _ = ∑ x ∈ Finset.range 64, ∑ j ∈ Finset.range 128, B (63-x) (127-j) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : ¬ 64+x < 64 := by omega
        have hr : 127-(64+x) = 63-x := by omega
        simp [foldParentRow, hx', hr]
      _ = ∑ x ∈ Finset.range 64, ∑ j ∈ Finset.range 128, B (63-x) j := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_range_reflect (fun j => B (63-x) j) 128
      _ = _ := Finset.sum_range_reflect (fun x => ∑ j ∈ Finset.range 128, B x j) 64
  rw [h₁,h₂,two_mul]

private theorem foldParentRow_mirror {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    foldParentRow (127-i) (127-j) = foldParentRow i j := by
  unfold foldParentRow
  by_cases h : i < 64
  · have hm : ¬127-i < 64 := by omega
    simp [h, hm, show 127-(127-i)=i by omega, show 127-(127-j)=j by omega]
  · have hm : 127-i < 64 := by omega
    simp [h, hm]

private theorem wrap_mirror (i : ℤ) : wrap (127-i) = 127-wrap i := by
  have he : i = (wrap i : ℤ) + (i/128)*128 := by rw [wrap_cast]; omega
  calc
    wrap (127-i) = wrap ((127-(wrap i : ℤ))+ (-(i/128))*128) := by congr 1; omega
    _ = wrap ((127-(wrap i : ℤ))) := wrap_shift _ _
    _ = 127-wrap i := by
      have h := wrap_lt i
      have he : ((127-wrap i : ℕ) : ℤ) = 127-(wrap i : ℤ) := by
        rw [Int.natCast_sub (by omega : wrap i ≤ 127)]
        rfl
      rw [← he]
      exact wrap_nat _ (by omega)

/-- Candidate ownership beyond the replayed half of the row grid. -/
def foldedCandidate (c : ℕ → ℕ → Candidate) (i j : ℕ) : Candidate :=
  c (foldParentRow i j).1 (foldParentRow i j).2

def parentTile (i j : ℕ) : Set Phase :=
  {q | q.1 ∈ tile (2 * radius) j ∧ q.2 ∈ tile (2 * radius) i}

private theorem parentTile_mirror {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    parentTile i j = mirrorPhase ⁻¹' parentTile (127-i) (127-j) := by
  ext q
  constructor
  · intro hq
    exact ⟨mirror_mem_parent_tile hj hq.1, mirror_mem_parent_tile hi hq.2⟩
  · intro hq
    change mirrorPhase q ∈ parentTile (127-i) (127-j) at hq
    have h : mirrorPhase (mirrorPhase q) ∈ parentTile (127-(127-i)) (127-(127-j)) :=
      ⟨mirror_mem_parent_tile (by omega) hq.1, mirror_mem_parent_tile (by omega) hq.2⟩
    simpa only [mirrorPhase_mirrorPhase, show 127-(127-i)=i by omega,
      show 127-(127-j)=j by omega] using h

private theorem parentCell_at {i j : ℕ} {d : Proposal} (hi : d.i = i) (hj : d.j = j) :
    parentCell d = parentTile i j := by simp only [parentCell, parentTile, hi, hj]

/-- A half-grid's real slabs certify the full grid, with the same height
interval and positive vertical derivative bound on each mirrored pair. -/
theorem folded_parent_slab (c : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 64, ∀ j < 128, ParentData (c i j) ∧ ParentGeometry (c i j))
    {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    let p := foldedCandidate c i j
    Slab (parentTile i j) (q48 p.cell.lo) (q48 p.cell.hi)
      (((parentRaw p eZ).lo : ℝ)/(denom precision : ℝ)) := by
  by_cases hh : i < 64
  · simp only [foldedCandidate, foldParentRow, ite_eq_left hh]
    rw [← parentCell_at (hidx i hh j hj).1 (hidx i hh j hj).2]
    exact parentSlab (c i j) (hg i hh j hj).1 (hg i hh j hj).2
  · simp only [foldedCandidate, foldParentRow, ite_eq_right hh]
    have hm : 127-i < 64 := by omega
    have hn : 127-j < 128 := by omega
    rw [parentTile_mirror hi hj, ← parentCell_at (hidx _ hm _ hn).1 (hidx _ hm _ hn).2]
    exact mirror_parent_slab (parentSlab _ (hg _ hm _ hn).1 (hg _ hm _ hn).2)

private def parentSide : ℝ := 2*(2*radius)

private theorem parentSide_pos : 0 < parentSide := by
  unfold parentSide
  linarith [radius_pos]

private theorem parentSide_period : parentSide * 128 = 2 * Real.pi := by
  unfold parentSide radius
  ring

private theorem rect_eq_parentTile (i j : ℕ) : rect parentSide (j,i) = parentTile i j := by
  ext q
  have coord (k : ℕ) (x : ℝ) :
      x/parentSide ∈ Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ)+1) ↔ x ∈ tile (2*radius) k := by
    simp only [Set.mem_Icc, tile, cut, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ parentSide_pos, div_le_iff₀ parentSide_pos]
    rw [mul_comm (k:ℝ), mul_comm ((k:ℝ)+1)]
    rfl
  exact and_congr (coord j q.1) (coord i q.2)

private theorem mirror_mem_parentRect {u : Site} {q : Phase} (hq : q ∈ rect parentSide u) :
    mirrorPhase q ∈ rect parentSide (127-u.1,127-u.2) := by
  have hPi : (2*Real.pi)/parentSide = 128 := by
    rw [← parentSide_period, mul_div_cancel_left₀ _ parentSide_pos.ne']
  rcases hq with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
  change ((2*Real.pi-q.1)/parentSide) ∈ Icc ((127-u.1 : ℤ) : ℝ) (((127-u.1 : ℤ) : ℝ)+1) ∧
    ((2*Real.pi-q.2)/parentSide) ∈ Icc ((127-u.2 : ℤ) : ℝ) (((127-u.2 : ℤ) : ℝ)+1)
  simp only [Set.mem_Icc, Int.cast_sub, Int.cast_ofNat, sub_div, hPi]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem folded_periodic_slabs (c : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 64, ∀ j < 128, ParentData (c i j) ∧ ParentGeometry (c i j)) (u : Site) :
    let p := foldedCandidate c (wrap u.2) (wrap u.1)
    Slab (rect parentSide u) (q48 p.cell.lo) (q48 p.cell.hi)
      (((parentRaw p eZ).lo : ℝ)/(denom precision : ℝ)) := by
  have h := folded_parent_slab c hidx hg (wrap_lt u.2) (wrap_lt u.1)
  rw [← rect_eq_parentTile] at h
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
  have hq (q : Phase) (hq : q ∈ rect parentSide u) :
      phaseShift q (-ix) (-iy) ∈ rect parentSide ((wrap u.1 : ℤ),(wrap u.2 : ℤ)) := by
    have hp := phaseShift_mem_rect parentSide_pos.ne' (N := 128) parentSide_period hq (-ix) (-iy)
    rwa [hu] at hp
  refine ⟨h.width,h.slope_pos,?_,?_,?_⟩
  · intro q hq'
    simpa only [phaseShift, G_translate] using h.lower _ (hq q hq')
  · intro q hq'
    simpa only [phaseShift, G_translate] using h.upper _ (hq q hq')
  · intro q hq' z hz
    simpa only [phaseShift, vertical_translate] using h.slope _ (hq q hq') z hz

/-- Build the actual positive periodic graph from half as many independently
checked parent cells. Neighbor overlaps are checked after reconstructing both
halves, including the seam and periodic wrap. -/
theorem periodic_folded_parent_graph (c : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hg : ∀ i < 64, ∀ j < 128, ParentData (c i j) ∧ ParentGeometry (c i j))
    (hh : ∀ i < 128, ∀ j < 128, ShareGuard (foldedCandidate c i j)
      (foldedCandidate c i ((j+1)%128)))
    (hv : ∀ i < 128, ∀ j < 128, ShareGuard (foldedCandidate c i j)
      (foldedCandidate c ((i+1)%128) j)) :
    ∃ T : Phase → ℝ, ContDiff ℝ 4 T ∧ (∀ q, 0 < T q) ∧
      (∀ q, G q (T q) = 0) ∧ (∀ q, 0 < vertical q (T q)) ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧ (∀ q, T (mirrorPhase q) = T q) ∧
      (∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
        let p := foldedCandidate c i j
        T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) := by
  let p := foldedCandidate c
  let L (u : Site) : ℝ := q48 (p (wrap u.2) (wrap u.1)).cell.lo
  let U (u : Site) : ℝ := q48 (p (wrap u.2) (wrap u.1)).cell.hi
  have interval_overlap (a b : Candidate) (h : ShareGuard a b) :
      ((Icc (q48 a.cell.lo : ℝ) (q48 a.cell.hi)) ∩
        (Icc (q48 b.cell.lo : ℝ) (q48 b.cell.hi))).Nonempty := by
    have hm := q48_strictMono.monotone
    exact ⟨q48 (max a.cell.lo b.cell.lo),
      ⟨hm (le_max_left _ _), hm (h.trans (min_le_left _ _))⟩,
      ⟨hm (le_max_right _ _), hm (h.trans (min_le_right _ _))⟩⟩
  have edges : FaceAdjacent L U := by
    intro x y
    constructor
    · simpa only [Share, L, U, wrap_succ] using
        interval_overlap _ _ (hh (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
    · simpa only [Share, L, U, wrap_succ] using
        interval_overlap _ _ (hv (wrap y) (wrap_lt y) (wrap x) (wrap_lt x))
  have hlo (u : Site) (x y : ℤ) : L (siteShift 128 u x y) = L u := by
    simp only [L, siteShift, Nat.cast_ofNat, wrap_shift]
  have hhi (u : Site) (x y : ℤ) : U (siteShift 128 u x y) = U u := by
    simp only [U, siteShift, Nat.cast_ofNat, wrap_shift]
  obtain ⟨T,hT,hper,hb⟩ := periodic_rect_graph parentSide_pos.ne' (N := 128) parentSide_period
    (folded_periodic_slabs c hidx hg) edges hlo hhi
  have cover (q : Phase) : ∃ u, q ∈ rect parentSide u := by
    have hq : q ∈ ⋃ u, rect parentSide u := by rw [rect_cover]; exact mem_univ q
    exact mem_iUnion.mp hq
  have hzero (q : Phase) : G q (T q) = 0 := by
    obtain ⟨u,hu⟩ := cover q
    exact (hb u q hu).2.1
  have hvert (q : Phase) : 0 < vertical q (T q) := by
    obtain ⟨u,hu⟩ := cover q
    exact (folded_periodic_slabs c hidx hg u).slope_pos.trans_le (hb u q hu).2.2
  have hpos (q : Phase) : 0 < T q := by
    obtain ⟨u,hu⟩ := cover q
    have hF := foldParentRow_bounds (wrap_lt u.2) (wrap_lt u.1)
    have h := (hg _ hF.1 _ hF.2).2.1
    have hl : 0 < L u := by
      simpa only [L,p,foldedCandidate,q48,Int.cast_zero,zero_div,Rat.cast_zero] using
        q48_strictMono h
    exact hl.trans (hb u q hu).1.1
  refine ⟨T,root_smooth_four hT.continuous hzero hvert,hpos,hzero,hvert,hper,?_,?_⟩
  · intro q
    obtain ⟨u,hu⟩ := cover q
    have ht := Ioo_subset_Icc_self (hb u q hu).1
    have hm := Ioo_subset_Icc_self (hb (127-u.1,127-u.2) (mirrorPhase q)
      (mirror_mem_parentRect hu)).1
    have he := foldParentRow_mirror (wrap_lt u.2) (wrap_lt u.1)
    have heL : L (127-u.1,127-u.2) = L u := by simp only [L,p,foldedCandidate,wrap_mirror,he]
    have heU : U (127-u.1,127-u.2) = U u := by simp only [U,p,foldedCandidate,wrap_mirror,he]
    change T (mirrorPhase q) ∈ Icc (L (127-u.1,127-u.2)) (U (127-u.1,127-u.2)) at hm
    rw [heL,heU] at hm
    exact root_eq_mirror_of_shared_slab (folded_periodic_slabs c hidx hg u) hzero hu ht hm
  · intro i hi j hj q hq
    have hr : q ∈ rect parentSide ((j : ℤ),(i : ℤ)) := rect_eq_parentTile i j ▸ hq
    have h := Ioo_subset_Icc_self (hb _ q hr).1
    simpa only [L,U,wrap_nat i hi,wrap_nat j hj] using h

/-- Identical fourth intervals may be used on both tiles reconstructed from
one checked cell. The real branch is the one chosen by the folded slabs. -/
theorem folded_real_fourth (c : ℕ → ℕ → Candidate)
    (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hcheck : ∀ i < 64, ∀ j < 128, CheckedCell (c i j) (W i j))
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hz : ∀ q, G q (T q) = 0)
    (hMirror : ∀ q, T (mirrorPhase q) = T q) {i j : ℕ} (hi : i < 128) (hj : j < 128)
    {q : Phase} (hq : q ∈ parentTile i j)
    (ht : T q ∈ Icc (q48 (foldedCandidate c i j).cell.lo : ℝ) (q48 (foldedCandidate c i j).cell.hi)) :
    let B := W (foldParentRow i j).1 (foldParentRow i j).2
    0 < vertical q (T q) ∧
    B.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
    B.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) := by
  by_cases h : i < 64
  · have hq' := parentCell_at (hidx i h j hj).1 (hidx i h j hj).2 ▸ hq
    simp only [foldedCandidate, foldParentRow, ite_eq_left h] at ht ⊢
    exact (hcheck i h j hj).real_bounds hT hz hq' ht
  · have hi' : 127-i < 64 := by omega
    have hj' : 127-j < 128 := by omega
    rw [parentTile_mirror hi hj] at hq
    have hq' : mirrorPhase q ∈ parentCell (c (127-i) (127-j)).cell := by
      rw [parentCell_at (hidx _ hi' _ hj').1 (hidx _ hi' _ hj').2]
      exact hq
    simp only [foldedCandidate, foldParentRow, ite_eq_right h] at ht ⊢
    exact (hcheck _ hi' _ hj').real_bounds_mirror hT hz hMirror hq' ht

/-- The frozen entropy threshold follows from the fine real midpoint budget
and the integer fourth budget over the checked 64-by-128 half-grid. -/
theorem entropy_of_folded_parent_graph {T : Phase → ℝ}
    (hT : ContDiff ℝ 4 T) (hz : ∀ q, G q (T q) = 0) (hp : ∀ q, 0 < vertical q (T q))
    (hper : ∀ q i j, T (phaseShift q i j) = T q)
    (hmrr : ∀ q, T (mirrorPhase q) = T q)
    (c : ℕ → ℕ → Candidate) (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hcheck : ∀ i < 64, ∀ j < 128, CheckedCell (c i j) (W i j))
    (ht : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
      let p := foldedCandidate c i j
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi))
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7)
    (hfour : (∑ i ∈ range 64, ∑ j ∈ range 128, (absMax (W i j).1 + absMax (W i j).2)) ≤
      (2500 : ℤ)*64*128*denom precision) :
    periodMean T < -(3549/1000000 : ℝ) := by
  let D : ℝ := denom precision
  have hD : 0 < D := denom_real_pos precision
  let B (x y : ℕ) := W (foldParentRow y x).1 (foldParentRow y x).2
  let Mx (x y : ℕ) : ℝ := (absMax (B x y).1 : ℝ)/D
  let My (x y : ℕ) : ℝ := (absMax (B x y).2 : ℝ)/D
  refine entropy_of_parent_fourth_boxes hT hp hper Mx My ?_ hm ?_
  · intro x hx y hy u hu v hv
    have hq : (u,v) ∈ parentTile y x := ⟨hu,hv⟩
    have h := folded_real_fourth c W hidx hcheck (hT.of_le (by norm_num)) hz hmrr hy hx hq
      (ht y hy x hx _ hq)
    exact ⟨(le_div_iff₀ hD).2 (absMax_scaled h.2.1), (le_div_iff₀ hD).2 (absMax_scaled h.2.2)⟩
  · have hfull : (∑ i ∈ range 128, ∑ j ∈ range 128, (absMax (B i j).1 + absMax (B i j).2)) ≤
        (2500 : ℤ)*128^2*denom precision := by
      rw [sum_comm (s := range 128) (t := range 128)]
      change (∑ i ∈ range 128, ∑ j ∈ range 128,
        (fun y x => absMax (W y x).1 + absMax (W y x).2)
          (foldParentRow i j).1 (foldParentRow i j).2) ≤ _
      rw [sum_foldParentRow (fun y x => absMax (W y x).1 + absMax (W y x).2)]
      calc
        _ ≤ 2 * ((2500 : ℤ)*64*128*denom precision) :=
          mul_le_mul_of_nonneg_left hfour (by norm_num)
        _ = _ := by ring
    have hfullR : ((∑ i ∈ range 128, ∑ j ∈ range 128,
        (absMax (B i j).1 + absMax (B i j).2) : ℤ) : ℝ) ≤ (2500 : ℝ)*128^2*D := by
      dsimp only [D]
      exact_mod_cast hfull
    simp only [Mx, My, ← add_div, ← sum_div]
    simp only [Int.cast_sum, Int.cast_add] at hfullR
    rw [div_div, mul_comm D]
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using hfullR)

#print axioms mirror_parent_slab
#print axioms mirror_mem_parent_tile
#print axioms slopeSq_mirrorPhase
#print axioms fourth_mirrorPhase
#print axioms CheckedCell.real_bounds_mirror
#print axioms sum_foldParentRow
#print axioms folded_parent_slab
#print axioms periodic_folded_parent_graph
#print axioms folded_real_fourth
#print axioms entropy_of_folded_parent_graph

end

end ABG4.FixedR42Parent
