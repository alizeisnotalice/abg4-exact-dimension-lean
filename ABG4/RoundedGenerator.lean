module

public import ABG4.PhysicalStage

@[expose] public section
namespace ABG4.RoundedGenerator
open Set Harmonic PhysicalStage
open scoped BigOperators

/-- Number of mesh squares along one axis of the R42 central square. -/
abbrev meshSize : ℕ := 2*r42MeshHalfCount

abbrev NodeIndex := Fin (meshSize+1) × Fin (meshSize+1)
abbrev TriangleIndex := Fin meshSize × Fin meshSize × Bool

private theorem meshSize_pos : 0 < meshSize := by
  unfold meshSize r42MeshHalfCount
  positivity

private theorem tau_pos : 0 < (Certificate.tau : ℝ) := by
  exact_mod_cast (show (0:ℚ) < Certificate.tau by decide +kernel)

private theorem c_pos : 0 < (Certificate.c : ℝ) := by
  exact_mod_cast (show (0:ℚ) < Certificate.c by decide +kernel)

/-- Horizontal coordinate in units of one mesh width, with origin at the
lower-left mesh node. -/
noncomputable def meshCoordinate (k : Fin 2) : Ambient 2 →ᵃ[ℝ] ℝ :=
  (Certificate.tau : ℝ)⁻¹ •
    ((PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) (𝕜 := ℝ) k).toAffineMap +
      AffineMap.const ℝ (Ambient 2) (Certificate.c : ℝ))

@[simp] theorem meshCoordinate_apply (k : Fin 2) (x : Ambient 2) :
    meshCoordinate k x = (x.ofLp k + (Certificate.c : ℝ)) / (Certificate.tau : ℝ) := by
  change (Certificate.tau : ℝ)⁻¹ * (x.ofLp k + (Certificate.c : ℝ)) = _
  rw [div_eq_mul_inv, mul_comm]

/-- Mesh node with the indicated horizontal and vertical indices. -/
noncomputable def node (i : NodeIndex) : Ambient 2 :=
  r42MeshNode (fun k => if k = 0 then i.1 else i.2)

private theorem cast_axis (j : ℕ) :
    (r42MeshAxis j : ℝ) = -(Certificate.c : ℝ) + (j : ℝ)*(Certificate.tau : ℝ) := by
  simp [r42MeshAxis]

@[simp] theorem node_first (i : NodeIndex) :
    (node i).ofLp 0 = (r42MeshAxis (i.1 : ℕ) : ℝ) := rfl

@[simp] theorem node_second (i : NodeIndex) :
    (node i).ofLp 1 = (r42MeshAxis (i.2 : ℕ) : ℝ) := rfl

@[simp] theorem meshCoordinate_node_first (i : NodeIndex) :
    meshCoordinate 0 (node i) = (i.1 : ℕ) := by
  rw [meshCoordinate_apply, node_first, cast_axis, div_eq_iff tau_pos.ne']
  ring

@[simp] theorem meshCoordinate_node_second (i : NodeIndex) :
    meshCoordinate 1 (node i) = (i.2 : ℕ) := by
  rw [meshCoordinate_apply, node_second, cast_axis, div_eq_iff tau_pos.ne']
  ring

private theorem meshSize_cast_mul :
    (meshSize : ℝ) * (Certificate.tau : ℝ) = 2*(Certificate.c : ℝ) := by
  have h : (r42MeshAxis meshSize : ℝ) = (Certificate.c : ℝ) :=
    congrArg (fun t : ℚ => (t : ℝ)) r42_meshAxis_endpoints.2.2
  rw [cast_axis] at h
  linarith only [h]

private theorem meshCoordinate_nonpos_iff (k : Fin 2) (x : Ambient 2) :
    meshCoordinate k x ≤ 0 ↔ x.ofLp k ≤ -(Certificate.c : ℝ) := by
  rw [meshCoordinate_apply, div_le_iff₀ tau_pos, zero_mul]
  constructor <;> intro h <;> linarith only [h]

private theorem meshSize_le_meshCoordinate_iff (k : Fin 2) (x : Ambient 2) :
    (meshSize : ℝ) ≤ meshCoordinate k x ↔ (Certificate.c : ℝ) ≤ x.ofLp k := by
  rw [meshCoordinate_apply, le_div_iff₀ tau_pos, meshSize_cast_mul]
  constructor <;> intro h <;> linarith only [h]

/-- Translate a normalized coordinate to its lower endpoint in a cell. -/
noncomputable def cellCoordinate (k : Fin 2) (i : Fin meshSize) : Ambient 2 →ᵃ[ℝ] ℝ :=
  meshCoordinate k - AffineMap.const ℝ (Ambient 2) ((i : ℕ) : ℝ)

@[simp] theorem cellCoordinate_apply (k : Fin 2) (i : Fin meshSize) (x : Ambient 2) :
    cellCoordinate k i x = meshCoordinate k x - ((i : ℕ) : ℝ) := rfl

/-- A mesh square is split below or above its lower-left to upper-right
diagonal. Both halves include that diagonal. -/
def triangleCell (i : TriangleIndex) : Set (Ambient 2) :=
  { x | cellCoordinate 0 i.1 x ∈ Icc (0:ℝ) 1 ∧
        cellCoordinate 1 i.2.1 x ∈ Icc (0:ℝ) 1 ∧
    if i.2.2 then cellCoordinate 1 i.2.1 x ≤ cellCoordinate 0 i.1 x
    else cellCoordinate 0 i.1 x ≤ cellCoordinate 1 i.2.1 x }

theorem triangleCell_closed (i : TriangleIndex) : IsClosed (triangleCell i) := by
  obtain ⟨i, j, b⟩ := i
  have hu : Continuous (cellCoordinate 0 i) := (cellCoordinate 0 i).continuous_of_finiteDimensional
  have hv : Continuous (cellCoordinate 1 j) := (cellCoordinate 1 j).continuous_of_finiteDimensional
  cases b
  · exact (isClosed_Icc.preimage hu).inter ((isClosed_Icc.preimage hv).inter (isClosed_le hu hv))
  · exact (isClosed_Icc.preimage hu).inter ((isClosed_Icc.preimage hv).inter (isClosed_le hv hu))

/-- The affine interpolating height on each indicated right triangle. -/
noncomputable def triangleHeight (h : NodeIndex → ℝ) (i : TriangleIndex) : Ambient 2 →ᵃ[ℝ] ℝ :=
  let u := cellCoordinate 0 i.1
  let v := cellCoordinate 1 i.2.1
  let h00 := h (i.1.castSucc, i.2.1.castSucc)
  let h11 := h (i.1.succ, i.2.1.succ)
  let C := AffineMap.const ℝ (Ambient 2)
  if i.2.2 then
    h00 • (C 1 - u) + h (i.1.succ, i.2.1.castSucc) • (u-v) + h11 • v
  else
    h00 • (C 1 - v) + h (i.1.castSucc, i.2.1.succ) • (v-u) + h11 • u

theorem triangleHeight_lower (h : NodeIndex → ℝ) (i j : Fin meshSize) (x : Ambient 2) :
    triangleHeight h (i,j,true) x =
      h (i.castSucc,j.castSucc) * (1-cellCoordinate 0 i x) +
      h (i.succ,j.castSucc) * (cellCoordinate 0 i x - cellCoordinate 1 j x) +
      h (i.succ,j.succ) * cellCoordinate 1 j x := rfl

theorem triangleHeight_upper (h : NodeIndex → ℝ) (i j : Fin meshSize) (x : Ambient 2) :
    triangleHeight h (i,j,false) x =
      h (i.castSucc,j.castSucc) * (1-cellCoordinate 1 j x) +
      h (i.castSucc,j.succ) * (cellCoordinate 1 j x - cellCoordinate 0 i x) +
      h (i.succ,j.succ) * cellCoordinate 0 i x := rfl

theorem triangleHeight_nonpos {h : NodeIndex → ℝ} (hh : ∀ i, h i ≤ 0)
    {i : TriangleIndex} {x : Ambient 2} (hx : x ∈ triangleCell i) :
    triangleHeight h i x ≤ 0 := by
  obtain ⟨i,j,b⟩ := i
  cases b
  · have hle : cellCoordinate 0 i x ≤ cellCoordinate 1 j x := hx.2.2
    rw [triangleHeight_upper]
    exact add_nonpos
      (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hh _) (sub_nonneg.mpr hx.2.1.2))
        (mul_nonpos_of_nonpos_of_nonneg (hh _) (sub_nonneg.mpr hle)))
      (mul_nonpos_of_nonpos_of_nonneg (hh _) hx.1.1)
  · have hle : cellCoordinate 1 j x ≤ cellCoordinate 0 i x := hx.2.2
    rw [triangleHeight_lower]
    exact add_nonpos
      (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hh _) (sub_nonneg.mpr hx.1.2))
        (mul_nonpos_of_nonpos_of_nonneg (hh _) (sub_nonneg.mpr hle)))
      (mul_nonpos_of_nonpos_of_nonneg (hh _) hx.2.1.1)

/-- The nodal tent of the fixed diagonal triangulation, in mesh coordinates.
It vanishes when either coordinate has absolute value at least one. -/
noncomputable def weight (u v : ℝ) : ℝ :=
  max 0 (1 - (max 0 (max u v) - min 0 (min u v)))

private theorem weight_zero_x {u v : ℝ} (h : u ≤ -1 ∨ 1 ≤ u) : weight u v = 0 := by
  unfold weight
  apply max_eq_left
  have hlo : min 0 (min u v) ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hhi : u ≤ max 0 (max u v) := (le_max_left _ _).trans (le_max_right _ _)
  rcases h with h | h
  · linarith only [h, hlo, le_max_left (0:ℝ) (max u v)]
  · linarith only [h, hhi, min_le_left (0:ℝ) (min u v)]

private theorem weight_comm (u v : ℝ) : weight u v = weight v u := by
  rw [weight, weight, max_comm u v, min_comm u v]

private theorem weight_zero_y {u v : ℝ} (h : v ≤ -1 ∨ 1 ≤ v) : weight u v = 0 :=
  (weight_comm _ _).trans (weight_zero_x h)

private theorem weight_pos_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) : weight u v = 1-max u v := by
  have hmin : 0 ≤ min u v := le_min hu hv
  have hmax : 0 ≤ max u v := hu.trans (le_max_left _ _)
  rw [weight, max_eq_right hmax, min_eq_left hmin, sub_zero,
    max_eq_right (sub_nonneg.mpr (max_le hu' hv'))]

private theorem weight_neg_neg {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0)
    (hu' : -1 ≤ u) (hv' : -1 ≤ v) : weight u v = 1+min u v := by
  have hmin : min u v ≤ 0 := (min_le_left _ _).trans hu
  have hmax : max u v ≤ 0 := max_le hu hv
  have hlow : -1 ≤ min u v := le_min hu' hv'
  rw [weight, max_eq_left hmax, min_eq_right hmin, zero_sub, sub_neg_eq_add,
    max_eq_right (by linarith only [hlow])]

private theorem weight_neg_pos {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) :
    weight u v = max 0 (1-v+u) := by
  have huv := hu.trans hv
  rw [weight, max_eq_right huv, max_eq_right hv, min_eq_left huv, min_eq_right hu]
  congr 1
  ring

private theorem weight_pos_neg {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 0) :
    weight u v = max 0 (1-u+v) :=
  (weight_comm _ _).trans (weight_neg_pos hv hu)

private theorem sum_adjacent {n : ℕ} (i : Fin n) (f : Fin (n+1) → ℝ)
    (hzero : ∀ k, k ≠ i.castSucc → k ≠ i.succ → f k = 0) :
    ∑ k, f k = f i.castSucc + f i.succ := by
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have he := congrArg Fin.val h
    change i.val = i.val+1 at he
    omega
  calc
    ∑ k, f k = ∑ k ∈ ({i.castSucc, i.succ} : Finset (Fin (n+1))), f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      apply hzero
      · exact fun he => hk (by simp [he])
      · exact fun he => hk (by simp [he])
    _ = f i.castSucc + f i.succ := by simp [hne]

private theorem outside_adjacent {n : ℕ} (i : Fin n) (x : ℝ)
    (hx : x ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ)+1 : ℝ)) (k : Fin (n+1))
    (hlo : k ≠ i.castSucc) (hhi : k ≠ i.succ) :
    x-(k : ℕ) ≤ -1 ∨ 1 ≤ x-(k : ℕ) := by
  have hne₀ : k.val ≠ i.val := fun h => hlo (Fin.ext h)
  have hne₁ : k.val ≠ i.val+1 := fun h => hhi (Fin.ext h)
  by_cases h : k.val < i.val
  · right
    have hh : (k.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith only [hh, hx.1]
  · left
    have hh : (i.val : ℝ)+2 ≤ k.val := by exact_mod_cast (show i.val+2 ≤ k.val by omega)
    linarith only [hh, hx.2]

/-- Global nodal interpolant, using one finite symbolic index per grid node. -/
noncomputable def interpolant (h : NodeIndex → ℝ) (x : Ambient 2) : ℝ :=
  ∑ i : Fin (meshSize+1), ∑ j : Fin (meshSize+1),
    h (i,j) * weight (meshCoordinate 0 x - (i : ℕ)) (meshCoordinate 1 x - (j : ℕ))

private theorem weight_four {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    weight u v = 1-max u v ∧
    weight (u-1) v = max 0 (u-v) ∧
    weight u (v-1) = max 0 (v-u) ∧
    weight (u-1) (v-1) = min u v := by
  have hu₀ : u-1 ≤ 0 := sub_nonpos.mpr hu.2
  have hv₀ : v-1 ≤ 0 := sub_nonpos.mpr hv.2
  refine ⟨weight_pos_pos hu.1 hv.1 hu.2 hv.2, ?_, ?_, ?_⟩
  · rw [weight_neg_pos hu₀ hv.1]
    congr 1
    ring
  · rw [weight_pos_neg hu.1 hv₀]
    congr 1
    ring
  · rw [weight_neg_neg hu₀ hv₀ (by linarith only [hu.1]) (by linarith only [hv.1])]
    by_cases h : u ≤ v
    · rw [min_eq_left h, min_eq_left (sub_le_sub_right h 1)]
      ring
    · have h' := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (sub_le_sub_right h' 1)]
      ring

/-- The global interpolant agrees with the indicated affine formula on every
closed mesh triangle. This includes the grid lines and diagonal seams. -/
theorem interpolant_eq_triangle (h : NodeIndex → ℝ) {i : TriangleIndex} {x : Ambient 2}
    (hx : x ∈ triangleCell i) : interpolant h x = triangleHeight h i x := by
  obtain ⟨i,j,b⟩ := i
  let X := meshCoordinate 0 x
  let Y := meshCoordinate 1 x
  let u := cellCoordinate 0 i x
  let v := cellCoordinate 1 j x
  have hu_def : u = X-(i : ℕ) := rfl
  have hv_def : v = Y-(j : ℕ) := rfl
  have hu : u ∈ Icc (0:ℝ) 1 := hx.1
  have hv : v ∈ Icc (0:ℝ) 1 := hx.2.1
  have hX : X ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ)+1 : ℝ) :=
    ⟨by linarith only [hu_def, hu.1], by linarith only [hu_def, hu.2]⟩
  have hY : Y ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ)+1 : ℝ) :=
    ⟨by linarith only [hv_def, hv.1], by linarith only [hv_def, hv.2]⟩
  let f (a d : Fin (meshSize+1)) := h (a,d) * weight (X-(a : ℕ)) (Y-(d : ℕ))
  have hsum (a : Fin (meshSize+1)) : ∑ d, f a d = f a j.castSucc + f a j.succ := by
    apply sum_adjacent j
    intro d hd₀ hd₁
    unfold f
    rw [weight_zero_y (outside_adjacent j Y hY d hd₀ hd₁), mul_zero]
  have hsum' : ∑ a, (∑ d, f a d) =
      (∑ d, f i.castSucc d) + (∑ d, f i.succ d) := by
    apply sum_adjacent i
    intro a ha₀ ha₁
    apply Finset.sum_eq_zero
    intro d _
    unfold f
    rw [weight_zero_x (outside_adjacent i X hX a ha₀ ha₁), mul_zero]
  have hplusX : X - ((i.succ.val : ℕ) : ℝ) = u-1 := by
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, hu_def]
    ring
  have hplusY : Y - ((j.succ.val : ℕ) : ℝ) = v-1 := by
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, hv_def]
    ring
  obtain ⟨hw₀₀, hw₁₀, hw₀₁, hw₁₁⟩ := weight_four hu hv
  change (∑ a, ∑ d, f a d) = _
  rw [hsum', hsum, hsum]
  simp only [f, Fin.val_castSucc, ← hu_def, ← hv_def, hplusX, hplusY,
    hw₀₀, hw₁₀, hw₀₁, hw₁₁]
  cases b
  · have hle : u ≤ v := hx.2.2
    rw [triangleHeight_upper, max_eq_right hle, min_eq_left hle,
      max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
    change h (i.castSucc,j.castSucc)*(1-v) + h (i.castSucc,j.succ)*(v-u) +
      (h (i.succ,j.castSucc)*0 + h (i.succ,j.succ)*u) =
        h (i.castSucc,j.castSucc)*(1-v) + h (i.castSucc,j.succ)*(v-u) + h (i.succ,j.succ)*u
    ring
  · have hle : v ≤ u := hx.2.2
    rw [triangleHeight_lower, max_eq_left hle, min_eq_right hle,
      max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
    change h (i.castSucc,j.castSucc)*(1-u) + h (i.castSucc,j.succ)*0 +
      (h (i.succ,j.castSucc)*(u-v) + h (i.succ,j.succ)*v) =
        h (i.castSucc,j.castSucc)*(1-u) + h (i.succ,j.castSucc)*(u-v) + h (i.succ,j.succ)*v
    ring

private theorem exists_adjacent {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) :
    ∃ i : Fin n, x ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ)+1 : ℝ) := by
  by_cases h : x < n
  · exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hx₀).mpr h⟩, Nat.floor_le hx₀,
      (Nat.lt_floor_add_one x).le⟩
  · have he : x = n := le_antisymm hx₁ (le_of_not_gt h)
    have hn' : 1 ≤ n := hn
    refine ⟨⟨n-1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    change (↑(n-1) : ℝ) ≤ x ∧ x ≤ (↑(n-1) : ℝ)+1
    rw [he, Nat.cast_sub hn', Nat.cast_one]
    constructor <;> linarith

/-- Closed triangles cover the full central square, including its outer rows. -/
theorem exists_triangleCell (x : Ambient 2)
    (h₀ : x.ofLp 0 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ))
    (h₁ : x.ofLp 1 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)) :
    ∃ i, x ∈ triangleCell i := by
  have limits (k : Fin 2) (hk : x.ofLp k ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)) :
      0 ≤ meshCoordinate k x ∧ meshCoordinate k x ≤ (meshSize : ℝ) := by
    rw [meshCoordinate_apply, le_div_iff₀ tau_pos, div_le_iff₀ tau_pos,
      zero_mul, meshSize_cast_mul]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  obtain ⟨i, hi⟩ := exists_adjacent meshSize_pos (limits 0 h₀).1 (limits 0 h₀).2
  obtain ⟨j, hj⟩ := exists_adjacent meshSize_pos (limits 1 h₁).1 (limits 1 h₁).2
  have hu : cellCoordinate 0 i x ∈ Icc (0:ℝ) 1 := by
    rw [cellCoordinate_apply]
    exact ⟨sub_nonneg.mpr hi.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using hi.2)⟩
  have hv : cellCoordinate 1 j x ∈ Icc (0:ℝ) 1 := by
    rw [cellCoordinate_apply]
    exact ⟨sub_nonneg.mpr hj.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using hj.2)⟩
  obtain h | h := le_total (cellCoordinate 0 i x) (cellCoordinate 1 j x)
  · exact ⟨(i,j,false), hu, hv, h⟩
  · exact ⟨(i,j,true), hu, hv, h⟩

private theorem separated_nodes {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (i.val : ℝ)-(j.val : ℝ) ≤ -1 ∨ 1 ≤ (i.val : ℝ)-(j.val : ℝ) := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have he : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith only [he]
  · right
    have he : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith only [he]

/-- The interpolating function takes exactly the supplied nodal heights. -/
theorem interpolant_node (h : NodeIndex → ℝ) (i : NodeIndex) :
    interpolant h (node i) = h i := by
  simp only [interpolant, meshCoordinate_node_first, meshCoordinate_node_second]
  rw [Fintype.sum_eq_single i.1, Fintype.sum_eq_single i.2]
  · simp [weight]
  · intro j hj
    rw [weight_zero_y (separated_nodes (Ne.symm hj)), mul_zero]
  · intro j hj
    apply Finset.sum_eq_zero
    intro k _
    rw [weight_zero_x (separated_nodes (Ne.symm hj)), mul_zero]

/-- Nodes on the outline of the central square. -/
def BoundaryNode (i : NodeIndex) : Prop :=
  i.1.val = 0 ∨ i.1.val = meshSize ∨ i.2.val = 0 ∨ i.2.val = meshSize

private theorem separated_outer {n : ℕ} {k : Fin (n+1)} {x : ℝ}
    (h : x ≤ 0 ∨ (n : ℝ) ≤ x) (h₀ : k.val ≠ 0) (h₁ : k.val ≠ n) :
    x-(k : ℕ) ≤ -1 ∨ 1 ≤ x-(k : ℕ) := by
  obtain h | h := h
  · left
    have hk : (1:ℝ) ≤ k.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h₀)
    linarith only [h, hk]
  · right
    have hk : (k.val : ℝ)+1 ≤ n := by
      exact_mod_cast (show k.val+1 ≤ n by have := k.isLt; omega)
    linarith only [h, hk]

/-- Flatness when at least one coordinate reaches or crosses the mesh outline. -/
theorem interpolant_zero_of_outer (h : NodeIndex → ℝ) (hzero : ∀ i, BoundaryNode i → h i = 0)
    (x : Ambient 2)
    (hx : x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
          x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1) :
    interpolant h x = 0 := by
  unfold interpolant
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hb : BoundaryNode (i,j)
  · rw [hzero _ hb, zero_mul]
  · have hi₀ : i.val ≠ 0 := fun e => hb (Or.inl e)
    have hi₁ : i.val ≠ meshSize := fun e => hb (Or.inr (Or.inl e))
    have hj₀ : j.val ≠ 0 := fun e => hb (Or.inr (Or.inr (Or.inl e)))
    have hj₁ : j.val ≠ meshSize := fun e => hb (Or.inr (Or.inr (Or.inr e)))
    rcases hx with hx | hx | hx | hx
    · rw [weight_zero_x (separated_outer (Or.inl ((meshCoordinate_nonpos_iff 0 x).mpr hx))
        hi₀ hi₁), mul_zero]
    · rw [weight_zero_x (separated_outer (Or.inr ((meshSize_le_meshCoordinate_iff 0 x).mpr hx))
        hi₀ hi₁), mul_zero]
    · rw [weight_zero_y (separated_outer (Or.inl ((meshCoordinate_nonpos_iff 1 x).mpr hx))
        hj₀ hj₁), mul_zero]
    · rw [weight_zero_y (separated_outer (Or.inr ((meshSize_le_meshCoordinate_iff 1 x).mpr hx))
        hj₀ hj₁), mul_zero]

/-- Half-planes closing the cap cellulation outside the unit parent square. -/
def externalCell (i : Fin 2 × Bool) : Set (Ambient 2) :=
  {x | if i.2 then (1/2 : ℝ) ≤ x.ofLp i.1 else x.ofLp i.1 ≤ -(1/2 : ℝ)}

theorem externalCell_closed (i : Fin 2 × Bool) : IsClosed (externalCell i) := by
  obtain ⟨i,b⟩ := i
  have hi := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  cases b
  · exact isClosed_le hi continuous_const
  · exact isClosed_le continuous_const hi

private theorem c_lt_half : (Certificate.c : ℝ) < 1/2 := by
  norm_num [Certificate.c, Certificate.a, Certificate.w]

theorem externalCell_off_center {i : Fin 2 × Bool} {x : Ambient 2} (hx : x ∈ externalCell i) :
    x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
      x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1 := by
  obtain ⟨i,b⟩ := i
  fin_cases i <;> cases b
  · exact Or.inl (by linarith only [show x.ofLp 0 ≤ -(1/2 : ℝ) from hx, c_lt_half])
  · exact Or.inr (Or.inl (c_lt_half.le.trans hx))
  · have hh : x.ofLp 1 ≤ -(1/2 : ℝ) := hx
    exact Or.inr (Or.inr (Or.inl (by linarith only [hh, c_lt_half])))
  · exact Or.inr (Or.inr (Or.inr (c_lt_half.le.trans hx)))

private theorem exists_externalCell (x : Ambient 2)
    (hx : ¬(x.ofLp 0 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ) ∧
            x.ofLp 1 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ))) :
    ∃ i, x ∈ externalCell i := by
  by_cases h₀ : -(1/2 : ℝ) ≤ x.ofLp 0
  · by_cases h₁ : x.ofLp 0 ≤ (1/2 : ℝ)
    · by_cases h₂ : -(1/2 : ℝ) ≤ x.ofLp 1
      · have h₃ : (1/2 : ℝ) < x.ofLp 1 := lt_of_not_ge (fun h => hx ⟨⟨h₀,h₁⟩,h₂,h⟩)
        exact ⟨(1,true),h₃.le⟩
      · exact ⟨(1,false),(le_of_not_ge h₂)⟩
    · exact ⟨(0,true),(le_of_not_ge h₁)⟩
  · exact ⟨(0,false),(le_of_not_ge h₀)⟩

/-- The real values of the exact rational, upward-rounded mesh samples. -/
noncomputable def roundedNodeHeight (tapered : Ambient 2 → ℝ) (i : NodeIndex) : ℝ :=
  (r42RationalHeight (tapered (node i)) : ℝ)

theorem roundedNodeHeight_bounds (tapered : Ambient 2 → ℝ) (i : NodeIndex)
    (hn : tapered (node i) ≤ 0) :
    tapered (node i) ≤ roundedNodeHeight tapered i ∧
    roundedNodeHeight tapered i < tapered (node i) + 1/(2:ℝ)^218 ∧
    roundedNodeHeight tapered i ≤ 0 := by
  rw [roundedNodeHeight, r42_rationalHeight_cast]
  exact roundedHeight_bounds (by positivity) hn

theorem roundedNodeHeight_zero (tapered : Ambient 2 → ℝ) (i : NodeIndex)
    (hz : tapered (node i) = 0) : roundedNodeHeight tapered i = 0 := by
  rw [roundedNodeHeight, hz, r42_rationalHeight_cast, roundedHeight_zero]

/-- Flatness of the tapered function outside its retained horizontal support. -/
def TaperedSupport (tapered : Ambient 2 → ℝ) : Prop :=
  ∀ x, (Certificate.a : ℝ)+(Certificate.w : ℝ) ≤ |x.ofLp 0| ∨
    (Certificate.a : ℝ)+(Certificate.w : ℝ) ≤ |x.ofLp 1| → tapered x = 0

theorem roundedNodeHeight_boundary (tapered : Ambient 2 → ℝ) (hz : TaperedSupport tapered)
    (i : NodeIndex) (hi : BoundaryNode i) : roundedNodeHeight tapered i = 0 := by
  have hc : (Certificate.a : ℝ)+(Certificate.w : ℝ) ≤ (Certificate.c : ℝ) := by
    exact_mod_cast (show Certificate.a + Certificate.w ≤ Certificate.c by decide +kernel)
  apply roundedNodeHeight_zero
  apply hz
  rcases hi with h | h | h | h
  · left
    simpa [node_first, h, r42_meshAxis_endpoints.1, abs_of_pos c_pos] using hc
  · left
    simpa [node_first, h, r42_meshAxis_endpoints.2.2, abs_of_pos c_pos] using hc
  · right
    simpa [node_second, h, r42_meshAxis_endpoints.1, abs_of_pos c_pos] using hc
  · right
    simpa [node_second, h, r42_meshAxis_endpoints.2.2, abs_of_pos c_pos] using hc


private theorem affine_weighted_gap {r a b c u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w = 1)
    (ha : 0 ≤ a ∧ a < r) (hb : 0 ≤ b ∧ b < r) (hc : 0 ≤ c ∧ c < r) :
    0 ≤ a*u+b*v+c*w ∧ a*u+b*v+c*w < r := by
  refine ⟨add_nonneg (add_nonneg (mul_nonneg ha.1 hu) (mul_nonneg hb.1 hv))
    (mul_nonneg hc.1 hw), ?_⟩
  let M := max a (max b c)
  have hM : M < r := max_lt ha.2 (max_lt hb.2 hc.2)
  apply lt_of_le_of_lt _ hM
  calc
    a*u+b*v+c*w ≤ M*u+M*v+M*w := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hv))
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hw)
    _ = M*(u+v+w) := by ring
    _ = M := by rw [hs,mul_one]

/-- The extra height caused by rounding lies in one height quantum on the
entire closed triangle, including its boundary. -/
theorem triangleHeight_rounding_gap (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) {i : TriangleIndex} {x : Ambient 2}
    (hx : x ∈ triangleCell i) :
    let g := triangleHeight (roundedNodeHeight tapered) i x -
      triangleHeight (fun j => tapered (node j)) i x
    0 ≤ g ∧ g < 1/(2:ℝ)^218 := by
  let r := 1/(2:ℝ)^218
  let e (j : NodeIndex) := roundedNodeHeight tapered j - tapered (node j)
  have hgap (j : NodeIndex) : 0 ≤ e j ∧ e j < r := by
    obtain ⟨h₀,h₁,_⟩ := roundedNodeHeight_bounds tapered j (hn _)
    exact ⟨sub_nonneg.mpr h₀, sub_lt_iff_lt_add.mpr (by simpa only [r,add_comm] using h₁)⟩
  obtain ⟨i,j,b⟩ := i
  let u := cellCoordinate 0 i x
  let v := cellCoordinate 1 j x
  have hU : u ∈ Icc (0:ℝ) 1 := hx.1
  have hV : v ∈ Icc (0:ℝ) 1 := hx.2.1
  dsimp only
  cases b
  · have hle : u ≤ v := hx.2.2
    rw [triangleHeight_upper, triangleHeight_upper]
    have he :
        triangleHeight (roundedNodeHeight tapered) (i,j,false) x -
          triangleHeight (fun j => tapered (node j)) (i,j,false) x =
        e (i.castSucc,j.castSucc)*(1-v) + e (i.castSucc,j.succ)*(v-u) + e (i.succ,j.succ)*u := by
      rw [triangleHeight_upper, triangleHeight_upper]
      dsimp only [e,u,v]
      ring
    rw [triangleHeight_upper, triangleHeight_upper] at he
    rw [he]
    exact affine_weighted_gap (sub_nonneg.mpr hV.2) (sub_nonneg.mpr hle) hU.1
      (by ring) (hgap _) (hgap _) (hgap _)
  · have hle : v ≤ u := hx.2.2
    rw [triangleHeight_lower, triangleHeight_lower]
    have he :
        triangleHeight (roundedNodeHeight tapered) (i,j,true) x -
          triangleHeight (fun j => tapered (node j)) (i,j,true) x =
        e (i.castSucc,j.castSucc)*(1-u) + e (i.succ,j.castSucc)*(u-v) + e (i.succ,j.succ)*v := by
      rw [triangleHeight_lower, triangleHeight_lower]
      dsimp only [e,u,v]
      ring
    rw [triangleHeight_lower, triangleHeight_lower] at he
    rw [he]
    exact affine_weighted_gap (sub_nonneg.mpr hU.2) (sub_nonneg.mpr hle) hV.1
      (by ring) (hgap _) (hgap _) (hgap _)

/-- Exact interpolation increments on the triangle with lower right-angle
vertex. The numerator coefficients are the two directed grid-edge rises. -/
theorem triangleHeight_lower_sub (h : NodeIndex → ℝ) (i j : Fin meshSize) (x y : Ambient 2) :
    (triangleHeight h (i,j,true) x - triangleHeight h (i,j,true) y) *
      (Certificate.tau : ℝ) =
      (h (i.succ,j.castSucc)-h (i.castSucc,j.castSucc)) * (x.ofLp 0-y.ofLp 0) +
      (h (i.succ,j.succ)-h (i.succ,j.castSucc)) * (x.ofLp 1-y.ofLp 1) := by
  simp only [triangleHeight_lower, cellCoordinate_apply, meshCoordinate_apply]
  field_simp [tau_pos.ne']
  ring

/-- Exact interpolation increments on the triangle with upper right-angle
vertex. The numerator coefficients are the two directed grid-edge rises. -/
theorem triangleHeight_upper_sub (h : NodeIndex → ℝ) (i j : Fin meshSize) (x y : Ambient 2) :
    (triangleHeight h (i,j,false) x - triangleHeight h (i,j,false) y) *
      (Certificate.tau : ℝ) =
      (h (i.succ,j.succ)-h (i.castSucc,j.succ)) * (x.ofLp 0-y.ofLp 0) +
      (h (i.castSucc,j.succ)-h (i.castSucc,j.castSucc)) * (x.ofLp 1-y.ofLp 1) := by
  simp only [triangleHeight_upper, cellCoordinate_apply, meshCoordinate_apply]
  field_simp [tau_pos.ne']
  ring


private theorem two_coordinate_bound {L a b d : ℝ} (hL : 0 ≤ L)
    (hab : a^2+b^2 ≤ (L*(Certificate.tau : ℝ))^2) (x y : Ambient 2)
    (hd : d*(Certificate.tau : ℝ) =
      a*(x.ofLp 0-y.ofLp 0)+b*(x.ofLp 1-y.ofLp 1)) :
    |d| ≤ L*dist x y := by
  let u := x.ofLp 0-y.ofLp 0
  let v := x.ofLp 1-y.ofLp 1
  have hn : (dist x y)^2 = u^2+v^2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hcs : (a*u+b*v)^2 ≤ (a^2+b^2)*(u^2+v^2) := by
    nlinarith only [sq_nonneg (a*v-b*u)]
  have hsq : (d*(Certificate.tau : ℝ))^2 ≤ (L*(Certificate.tau : ℝ))^2*(dist x y)^2 := by
    rw [hd, hn]
    exact hcs.trans (mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hsq' : (|d| *(Certificate.tau : ℝ))^2 ≤ (L*dist x y*(Certificate.tau : ℝ))^2 := by
    rw [mul_pow, sq_abs]
    convert hsq using 1 <;> ring
  have hnonneg : 0 ≤ L*dist x y*(Certificate.tau : ℝ) := mul_nonneg (mul_nonneg hL dist_nonneg) tau_pos.le
  have hle := (sq_le_sq₀ (mul_nonneg (abs_nonneg _) tau_pos.le) hnonneg).mp hsq'
  exact le_of_mul_le_mul_right hle tau_pos

/-- A squared bound on the two directed edge rises certifies the Euclidean
slope of the lower mesh triangle. -/
theorem triangleHeight_lower_slope (h : NodeIndex → ℝ) (i j : Fin meshSize)
    {L : ℝ} (hL : 0 ≤ L)
    (hedges :
      (h (i.succ,j.castSucc)-h (i.castSucc,j.castSucc))^2 +
      (h (i.succ,j.succ)-h (i.succ,j.castSucc))^2 ≤ (L*(Certificate.tau : ℝ))^2)
    (x y : Ambient 2) :
    |triangleHeight h (i,j,true) x - triangleHeight h (i,j,true) y| ≤ L*dist x y :=
  two_coordinate_bound hL hedges x y (triangleHeight_lower_sub h i j x y)

/-- A squared bound on the two directed edge rises certifies the Euclidean
slope of the upper mesh triangle. -/
theorem triangleHeight_upper_slope (h : NodeIndex → ℝ) (i j : Fin meshSize)
    {L : ℝ} (hL : 0 ≤ L)
    (hedges :
      (h (i.succ,j.succ)-h (i.castSucc,j.succ))^2 +
      (h (i.castSucc,j.succ)-h (i.castSucc,j.castSucc))^2 ≤ (L*(Certificate.tau : ℝ))^2)
    (x y : Ambient 2) :
    |triangleHeight h (i,j,false) x - triangleHeight h (i,j,false) y| ≤ L*dist x y :=
  two_coordinate_bound hL hedges x y (triangleHeight_upper_sub h i j x y)


/-- The mesh width is exactly the published octadic width. -/
theorem mesh_width : Certificate.tau = 1/(8:ℚ)^53 := by
  decide +kernel

/-- The rounded sample is the least height-grid multiple above the input. -/
theorem roundedNodeHeight_minimal (tapered : Ambient 2 → ℝ) (i : NodeIndex) (k : ℤ)
    (hk : tapered (node i) ≤ (1/(2:ℝ)^218)*k) :
    roundedNodeHeight tapered i ≤ (1/(2:ℝ)^218)*k := by
  let α := (1:ℝ)/2^218
  have hα : 0 < α := by dsimp [α]; positivity
  have hdiv : tapered (node i) / α ≤ (k : ℝ) := by
    rw [div_le_iff₀ hα, mul_comm]
    exact hk
  rw [roundedNodeHeight, r42_rationalHeight_cast]
  change α*(⌈tapered (node i)/α⌉ : ℤ) ≤ α*k
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Int.ceil_le.mpr hdiv)) hα.le

/-- For a nonpositive tapered input, capping the exact upward-rounded sample
at zero leaves its value equal to the prescribed rounded node. -/
theorem roundedNodeHeight_eq_capped (tapered : Ambient 2 → ℝ) (i : NodeIndex)
    (hn : tapered (node i) ≤ 0) :
    roundedNodeHeight tapered i =
      min 0 (roundedHeight (1/(2:ℝ)^218) (tapered (node i))) := by
  rw [roundedNodeHeight, r42_rationalHeight_cast,
    min_eq_right (roundedHeight_bounds (by positivity) hn).2.2]

private theorem meshCoordinate_sub_axis (k : Fin 2) (x : Ambient 2) (i : ℕ) :
    meshCoordinate k x-(i : ℝ) = (x.ofLp k-(r42MeshAxis i : ℝ))/(Certificate.tau : ℝ) := by
  rw [meshCoordinate_apply, cast_axis]
  field_simp [tau_pos.ne']
  ring

private theorem weight_zero_near_outer {k : Fin 2} {x : Ambient 2} {i : ℕ}
    (hx : (Certificate.a : ℝ)+(Certificate.w : ℝ)+(Certificate.tau : ℝ) ≤ |x.ofLp k|)
    (hi : |(r42MeshAxis i : ℝ)| < (Certificate.a : ℝ)+(Certificate.w : ℝ)) :
    meshCoordinate k x-(i : ℝ) ≤ -1 ∨ 1 ≤ meshCoordinate k x-(i : ℝ) := by
  have hd := abs_sub_abs_le_abs_sub (x.ofLp k) (r42MeshAxis i : ℝ)
  have h : 1 ≤ |meshCoordinate k x-(i : ℝ)| := by
    rw [meshCoordinate_sub_axis, abs_div, abs_of_pos tau_pos, le_div_iff₀ tau_pos, one_mul]
    linarith only [hx,hi,hd]
  exact le_abs'.mp h

/-- With a tapered input supported in the central core, one further mesh
step suffices for the entire rounded interpolant to be flat. -/
theorem rounded_interpolant_zero_off_collar (tapered : Ambient 2 → ℝ)
    (hz : TaperedSupport tapered) (x : Ambient 2)
    (hx : (Certificate.a : ℝ)+(Certificate.w : ℝ)+(Certificate.tau : ℝ) ≤ |x.ofLp 0| ∨
          (Certificate.a : ℝ)+(Certificate.w : ℝ)+(Certificate.tau : ℝ) ≤ |x.ofLp 1|) :
    interpolant (roundedNodeHeight tapered) x = 0 := by
  unfold interpolant
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rcases hx with hx | hx
  · by_cases hi : (Certificate.a : ℝ)+(Certificate.w : ℝ) ≤ |(r42MeshAxis ↑i : ℝ)|
    · have ht := hz (node (i,j)) (Or.inl (by simpa only [node_first] using hi))
      rw [roundedNodeHeight_zero _ _ ht, zero_mul]
    · rw [weight_zero_x (weight_zero_near_outer hx (lt_of_not_ge hi)), mul_zero]
  · by_cases hj : (Certificate.a : ℝ)+(Certificate.w : ℝ) ≤ |(r42MeshAxis ↑j : ℝ)|
    · have ht := hz (node (i,j)) (Or.inr (by simpa only [node_second] using hj))
      rw [roundedNodeHeight_zero _ _ ht, zero_mul]
    · rw [weight_zero_y (weight_zero_near_outer hx (lt_of_not_ge hj)), mul_zero]

/-- Planar corners of a mesh facet, in the order lower-left, right-angle
corner, upper-right. -/
noncomputable def triangleVertex (i : TriangleIndex) (k : Fin 3) : Ambient 2 :=
  if k = 0 then node (i.1.castSucc,i.2.1.castSucc)
  else if k = 2 then node (i.1.succ,i.2.1.succ)
  else if i.2.2 then node (i.1.succ,i.2.1.castSucc)
  else node (i.1.castSucc,i.2.1.succ)

private theorem triangleCell_convex (i : TriangleIndex) : Convex ℝ (triangleCell i) := by
  obtain ⟨i,j,b⟩ := i
  let u := cellCoordinate 0 i
  let v := cellCoordinate 1 j
  have hu := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).affine_preimage u
  have hv := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).affine_preimage v
  cases b
  · have hc : triangleCell (i,j,false) = u ⁻¹' Icc 0 1 ∩ (v ⁻¹' Icc 0 1 ∩ (u-v) ⁻¹' Iic 0) := by
      ext x
      simp only [triangleCell, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, mem_inter_iff,
        mem_preimage, mem_Iic, FunLike.coe_sub, Pi.sub_apply, sub_nonpos, u, v]
    rw [hc]
    exact hu.inter (hv.inter ((convex_Iic (𝕜 := ℝ) (0:ℝ)).affine_preimage (u-v)))
  · have hc : triangleCell (i,j,true) = u ⁻¹' Icc 0 1 ∩ (v ⁻¹' Icc 0 1 ∩ (v-u) ⁻¹' Iic 0) := by
      ext x
      simp only [triangleCell, mem_ofPred_eq, ↓reduceIte, mem_inter_iff, mem_preimage,
        mem_Iic, FunLike.coe_sub, Pi.sub_apply, sub_nonpos, u, v]
    rw [hc]
    exact hu.inter (hv.inter ((convex_Iic (𝕜 := ℝ) (0:ℝ)).affine_preimage (v-u)))

theorem triangleVertex_mem (i : TriangleIndex) (k : Fin 3) : triangleVertex i k ∈ triangleCell i := by
  obtain ⟨i,j,b⟩ := i
  cases b <;> fin_cases k <;>
    norm_num [triangleVertex, triangleCell, Fin.val_succ, -meshCoordinate_apply, add_comm]

private noncomputable def barycentric (i : TriangleIndex) (x : Ambient 2) (k : Fin 3) : ℝ :=
  let u := cellCoordinate 0 i.1 x
  let v := cellCoordinate 1 i.2.1 x
  if i.2.2 then
    if k = 0 then 1-u else if k = 1 then u-v else v
  else
    if k = 0 then 1-v else if k = 1 then v-u else u

private theorem barycentric_nonneg {i : TriangleIndex} {x : Ambient 2}
    (hx : x ∈ triangleCell i) (k : Fin 3) : 0 ≤ barycentric i x k := by
  obtain ⟨i,j,b⟩ := i
  have hu : cellCoordinate 0 i x ∈ Icc (0:ℝ) 1 := hx.1
  have hv : cellCoordinate 1 j x ∈ Icc (0:ℝ) 1 := hx.2.1
  cases b
  · have hc : cellCoordinate 0 i x ≤ cellCoordinate 1 j x := hx.2.2
    fin_cases k <;> norm_num [barycentric, -cellCoordinate_apply]
    all_goals linarith only [hu.1, hu.2, hv.1, hv.2, hc]
  · have hc : cellCoordinate 1 j x ≤ cellCoordinate 0 i x := hx.2.2
    fin_cases k <;> norm_num [barycentric, -cellCoordinate_apply]
    all_goals linarith only [hu.1, hu.2, hv.1, hv.2, hc]

private theorem barycentric_sum (i : TriangleIndex) (x : Ambient 2) :
    ∑ k : Fin 3, barycentric i x k = 1 := by
  obtain ⟨i,j,b⟩ := i
  cases b <;> norm_num [Fin.sum_univ_three, barycentric]

private theorem barycentric_reconstruct (i : TriangleIndex) (x : Ambient 2) :
    ∑ k : Fin 3, barycentric i x k • triangleVertex i k = x := by
  obtain ⟨i,j,b⟩ := i
  apply WithLp.ofLp_injective
  funext k
  rw [Fin.sum_univ_three]
  cases b <;> fin_cases k <;>
    norm_num [barycentric, triangleVertex, Fin.val_succ, meshCoordinate_apply, cast_axis,
      WithLp.ofLp_add, WithLp.ofLp_smul] <;> field_simp [tau_pos.ne'] <;> ring_nf <;> rfl

/-- The closed mesh cells are exactly the convex hulls of their three
published planar corners. -/
theorem triangleCell_eq_convexHull (i : TriangleIndex) :
    triangleCell i = convexHull ℝ (range (triangleVertex i)) := by
  apply Subset.antisymm
  · intro x hx
    rw [← barycentric_reconstruct i x]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => barycentric_nonneg hx k)
      (barycentric_sum i x) (fun k _ => subset_convexHull ℝ _ (mem_range_self k))
  · exact convexHull_min (range_subset_iff.mpr (triangleVertex_mem i)) (triangleCell_convex i)

def xCoord (x : Ambient 2) : ℝ := x.ofLp 0
def yCoord (x : Ambient 2) : ℝ := x.ofLp 1

/-- The four frames used for the square annulus.  The first coordinate is
outward normal to the corresponding side, and the second is its positive
quarter-turn. -/
noncomputable def ringP (r : Fin 4) (x : Ambient 2) : ℝ :=
  if r = 0 then xCoord x else if r = 1 then yCoord x else
  if r = 2 then -xCoord x else -yCoord x

noncomputable def ringQ (r : Fin 4) (x : Ambient 2) : ℝ :=
  if r = 0 then yCoord x else if r = 1 then -xCoord x else
  if r = 2 then -yCoord x else xCoord x

private theorem continuous_xCoord : Continuous xCoord :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0

private theorem continuous_yCoord : Continuous yCoord :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1

private theorem continuous_ringP (r : Fin 4) : Continuous (ringP r) := by
  by_cases h0 : r = 0
  · have e : ringP r = xCoord := by funext x; simp [ringP, h0]
    rw [e]; exact continuous_xCoord
  by_cases h1 : r = 1
  · have e : ringP r = yCoord := by funext x; simp [ringP, h1]
    rw [e]; exact continuous_yCoord
  by_cases h2 : r = 2
  · have e : ringP r = -xCoord := by funext x; simp [ringP, h2]
    rw [e]; exact continuous_xCoord.neg
  have e : ringP r = -yCoord := by funext x; simp [ringP, h0, h1, h2]
  rw [e]; exact continuous_yCoord.neg

private theorem continuous_ringQ (r : Fin 4) : Continuous (ringQ r) := by
  by_cases h0 : r = 0
  · have e : ringQ r = yCoord := by funext x; simp [ringQ, h0]
    rw [e]; exact continuous_yCoord
  by_cases h1 : r = 1
  · have e : ringQ r = -xCoord := by funext x; simp [ringQ, h1]
    rw [e]; exact continuous_xCoord.neg
  by_cases h2 : r = 2
  · have e : ringQ r = -yCoord := by funext x; simp [ringQ, h2]
    rw [e]; exact continuous_yCoord.neg
  have e : ringQ r = xCoord := by funext x; simp [ringQ, h0, h1, h2]
  rw [e]; exact continuous_xCoord

/-- Signed affine function for the diagonal from `(c,-c)` to `(1/2,1/2)`
in a side frame. -/
noncomputable def ringDiagonal (r : Fin 4) (x : Ambient 2) : ℝ :=
  ringQ r x - ((1/2 + (Certificate.c : ℝ)) / (1/2 - (Certificate.c : ℝ))) *
    (ringP r x - (Certificate.c : ℝ)) + (Certificate.c : ℝ)

private theorem continuous_ringDiagonal (r : Fin 4) : Continuous (ringDiagonal r) := by
  exact ((continuous_ringQ r).sub
    (continuous_const.mul ((continuous_ringP r).sub continuous_const))).add continuous_const

/-- The two closed triangles in a rotated flat-ring trapezoid.  At the diagonal
both marks are retained, as required for a closed cellulation. -/
def ringCell (i : Fin 4 × Bool) : Set (Ambient 2) :=
  {x | (Certificate.c : ℝ) ≤ ringP i.1 x ∧ ringP i.1 x ≤ 1/2 ∧
    -ringP i.1 x ≤ ringQ i.1 x ∧ ringQ i.1 x ≤ ringP i.1 x ∧
    if i.2 then ringDiagonal i.1 x ≤ 0 else 0 ≤ ringDiagonal i.1 x}

theorem ringCell_closed (i : Fin 4 × Bool) : IsClosed (ringCell i) := by
  obtain ⟨r,b⟩ := i
  have hp := continuous_ringP r
  have hq := continuous_ringQ r
  have hd := continuous_ringDiagonal r
  cases b
  · exact (isClosed_le continuous_const hp).inter
      ((isClosed_le hp continuous_const).inter
      ((isClosed_le (hp.neg) hq).inter
      ((isClosed_le hq hp).inter (isClosed_le continuous_const hd))))
  · exact (isClosed_le continuous_const hp).inter
      ((isClosed_le hp continuous_const).inter
      ((isClosed_le (hp.neg) hq).inter
      ((isClosed_le hq hp).inter (isClosed_le hd continuous_const))))

theorem ringCell_off_center {i : Fin 4 × Bool} {x : Ambient 2} (hx : x ∈ ringCell i) :
    xCoord x ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ xCoord x ∨
      yCoord x ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ yCoord x := by
  rcases i with ⟨r,b⟩
  rcases hx with ⟨hp, _, _, _, _⟩
  fin_cases r
  · exact Or.inr (Or.inl (by simpa [ringP, xCoord] using hp))
  · exact Or.inr (Or.inr (Or.inr (by simpa [ringP, yCoord] using hp)))
  · left
    have h : (Certificate.c : ℝ) ≤ -xCoord x := by simpa [ringP] using hp
    linarith
  · exact Or.inr (Or.inr (Or.inl (by
      have h : (Certificate.c : ℝ) ≤ -yCoord x := by simpa [ringP] using hp
      linarith)))

theorem exists_ringCell_of_frame (r : Fin 4) (x : Ambient 2)
    (hp0 : (Certificate.c : ℝ) ≤ ringP r x) (hp1 : ringP r x ≤ 1/2)
    (hq0 : -ringP r x ≤ ringQ r x) (hq1 : ringQ r x ≤ ringP r x) :
    ∃ b, x ∈ ringCell (r,b) := by
  by_cases hd : ringDiagonal r x ≤ 0
  · exact ⟨true, hp0, hp1, hq0, hq1, hd⟩
  · exact ⟨false, hp0, hp1, hq0, hq1, le_of_not_ge hd⟩


/-- The eight ring cells cover all off-center points in the parent square. -/
theorem exists_ringCell (x : Ambient 2)
    (h₀ : x.ofLp 0 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ))
    (h₁ : x.ofLp 1 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ))
    (hx : x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
      x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1) :
    ∃ i, x ∈ ringCell i := by
  let u := xCoord x
  let v := yCoord x
  have he₀ : u = xCoord x := rfl
  have he₁ : v = yCoord x := rfl
  have hu : |u| ≤ 1/2 := abs_le.mpr h₀
  have hv : |v| ≤ 1/2 := abs_le.mpr h₁
  have hc : (Certificate.c : ℝ) ≤ |u| ∨ (Certificate.c : ℝ) ≤ |v| := by
    rcases hx with h | h | h | h
    · left
      have h' : (Certificate.c : ℝ) ≤ -u := by
        change (Certificate.c : ℝ) ≤ -x.ofLp 0
        linarith only [h]
      exact h'.trans (neg_le_abs u)
    · exact Or.inl (h.trans (le_abs_self u))
    · right
      have h' : (Certificate.c : ℝ) ≤ -v := by
        change (Certificate.c : ℝ) ≤ -x.ofLp 1
        linarith only [h]
      exact h'.trans (neg_le_abs v)
    · exact Or.inr (h.trans (le_abs_self v))
  have by_frame (r : Fin 4) (hp0 : (Certificate.c : ℝ) ≤ ringP r x)
      (hp1 : ringP r x ≤ 1/2) (hq : |ringQ r x| ≤ ringP r x) : ∃ i, x ∈ ringCell i := by
    obtain ⟨b,hb⟩ := exists_ringCell_of_frame r x hp0 hp1 (abs_le.mp hq).1 (abs_le.mp hq).2
    exact ⟨(r,b),hb⟩
  rcases le_total |v| |u| with huv | hvu
  · have hc' := hc.elim id (fun h => h.trans huv)
    rcases le_total 0 u with hs | hs
    · apply by_frame 0
      · simpa [ringP, ← he₀, abs_of_nonneg hs] using hc'
      · simpa [ringP, ← he₀, abs_of_nonneg hs] using hu
      · simpa [ringP, ringQ, ← he₀, ← he₁, abs_of_nonneg hs] using huv
    · apply by_frame 2
      · simpa [ringP, ← he₀, abs_of_nonpos hs] using hc'
      · simpa [ringP, ← he₀, abs_of_nonpos hs] using hu
      · simpa [ringP, ringQ, ← he₀, ← he₁, abs_of_nonpos hs, abs_neg] using huv
  · have hc' := hc.elim (fun h => h.trans hvu) id
    rcases le_total 0 v with hs | hs
    · apply by_frame 1
      · simpa [ringP, ← he₁, abs_of_nonneg hs] using hc'
      · simpa [ringP, ← he₁, abs_of_nonneg hs] using hv
      · simpa [ringP, ringQ, ← he₀, ← he₁, abs_of_nonneg hs, abs_neg] using hvu
    · apply by_frame 3
      · simpa [ringP, ← he₁, abs_of_nonpos hs] using hc'
      · simpa [ringP, ← he₁, abs_of_nonpos hs] using hv
      · simpa [ringP, ringQ, ← he₀, ← he₁, abs_of_nonpos hs] using hvu

/-- The bounded parent facets have triangle or ring indices. The exterior
half-planes extend the flat height to the rest of the ambient plane. -/
abbrev FacetIndex := TriangleIndex ⊕ (Fin 4 × Bool)
abbrev ProfileCellIndex := FacetIndex ⊕ (Fin 2 × Bool)

def profileCell : ProfileCellIndex → Set (Ambient 2)
  | .inl (.inl i) => triangleCell i
  | .inl (.inr i) => ringCell i
  | .inr i => externalCell i

noncomputable def profileAffineHeight (h : NodeIndex → ℝ) :
    ProfileCellIndex → Ambient 2 →ᵃ[ℝ] ℝ
  | .inl (.inl i) => triangleHeight h i
  | .inl (.inr _) | .inr _ => 0

theorem profileCell_closed (i : ProfileCellIndex) : IsClosed (profileCell i) := by
  rcases i with (i | i) | i
  · exact triangleCell_closed i
  · exact ringCell_closed i
  · exact externalCell_closed i

private theorem exists_profileCell (x : Ambient 2) : ∃ i, x ∈ profileCell i := by
  by_cases hp : x.ofLp 0 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ) ∧
      x.ofLp 1 ∈ Icc (-(1/2 : ℝ)) (1/2 : ℝ)
  · by_cases hc : x.ofLp 0 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ) ∧
        x.ofLp 1 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)
    · obtain ⟨i, hi⟩ := exists_triangleCell x hc.1 hc.2
      exact ⟨.inl (.inl i), hi⟩
    · have houter : x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
          x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1 := by
        by_contra! h
        exact hc ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.1.le,h.2.2.2.le⟩
      obtain ⟨i,hi⟩ := exists_ringCell x hp.1 hp.2 houter
      exact ⟨.inl (.inr i),hi⟩
  · obtain ⟨i,hi⟩ := exists_externalCell x hp
    exact ⟨.inr i,hi⟩

theorem profileAffineHeight_eq_interpolant (h : NodeIndex → ℝ)
    (hb : ∀ i, BoundaryNode i → h i = 0) {i : ProfileCellIndex} {x : Ambient 2}
    (hx : x ∈ profileCell i) : profileAffineHeight h i x = interpolant h x := by
  rcases i with (i | i) | i
  · exact (interpolant_eq_triangle h (i := i) hx).symm
  · exact (interpolant_zero_of_outer h hb x (ringCell_off_center (i := i) hx)).symm
  · exact (interpolant_zero_of_outer h hb x (externalCell_off_center (i := i) hx)).symm

theorem profileAffineHeight_nonpos (h : NodeIndex → ℝ) (hh : ∀ i, h i ≤ 0)
    {i : ProfileCellIndex} {x : Ambient 2} (hx : x ∈ profileCell i) :
    profileAffineHeight h i x ≤ 0 := by
  rcases i with (i | i) | i
  · exact triangleHeight_nonpos hh (i := i) hx
  · exact le_rfl
  · exact le_rfl

/-- The two triangles per grid square, eight ring cells, and four exterior half-planes. -/
def profileCellCount : ℕ := meshSize*(meshSize*2) + 4*2 + 2*2

/-- Native grid, ring, and exterior indices as used in the finite CapProfile. -/
def profileIndex : ProfileCellIndex ≃ Fin profileCellCount :=
  let triangle : TriangleIndex ≃ Fin (meshSize*(meshSize*2)) :=
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
      finProdFinEquiv)).trans finProdFinEquiv
  let ring : Fin 4 × Bool ≃ Fin (4*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  let exterior : Fin 2 × Bool ≃ Fin (2*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  let facet := (Equiv.sumCongr triangle ring).trans finSumFinEquiv
  (Equiv.sumCongr facet exterior).trans finSumFinEquiv

theorem profileCellCount_eq : Fintype.card ProfileCellIndex = profileCellCount :=
  (Fintype.card_congr profileIndex).trans (Fintype.card_fin _)

/-- A cap built from arbitrary nonpositive mesh samples that are zero on the
central square outline. The eight flat-ring facets remain separately marked. -/
noncomputable def nodalProfile (h : NodeIndex → ℝ) (hh : ∀ i, h i ≤ 0)
    (hb : ∀ i, BoundaryNode i → h i = 0) : CapProfile where
  cellCount := profileCellCount
  cell := fun i => profileCell (profileIndex.symm i)
  affineHeight := fun i => profileAffineHeight h (profileIndex.symm i)
  closedCell := fun i => profileCell_closed (profileIndex.symm i)
  covers := by
    ext x
    refine ⟨fun _ => mem_univ x, fun _ => ?_⟩
    obtain ⟨i,hi⟩ := exists_profileCell x
    exact mem_iUnion.mpr ⟨profileIndex i, (profileIndex.symm_apply_apply i).symm ▸ hi⟩
  agree := fun i j _ hi hj =>
    (profileAffineHeight_eq_interpolant h hb (i := profileIndex.symm i) hi).trans
      (profileAffineHeight_eq_interpolant h hb (i := profileIndex.symm j) hj).symm
  downward := fun i _ hi => profileAffineHeight_nonpos h hh (i := profileIndex.symm i) hi

@[simp] theorem nodalProfile_cell (h : NodeIndex → ℝ) (hh : ∀ i, h i ≤ 0)
    (hb : ∀ i, BoundaryNode i → h i = 0) (i : ProfileCellIndex) :
    (nodalProfile h hh hb).cell (profileIndex i) = profileCell i := by
  change profileCell (profileIndex.symm (profileIndex i)) = profileCell i
  exact congrArg profileCell (profileIndex.symm_apply_apply i)

theorem nodalProfile_height (h : NodeIndex → ℝ) (hh : ∀ i, h i ≤ 0)
    (hb : ∀ i, BoundaryNode i → h i = 0) (x : Ambient 2) :
    (nodalProfile h hh hb).height x = interpolant h x := by
  let P := nodalProfile h hh hb
  obtain ⟨i,hi⟩ := P.exists_cell x
  exact (P.height_eq hi).trans
    (profileAffineHeight_eq_interpolant h hb (i := profileIndex.symm i) hi)

/-- The finite R42 marked profile from the specified tapered zero function.
Central cells use the published diagonal and exact rational upward rounding. -/
noncomputable def roundedProfile (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered) : CapProfile :=
  nodalProfile (roundedNodeHeight tapered)
    (fun i => (roundedNodeHeight_bounds tapered i (hn _)).2.2)
    (roundedNodeHeight_boundary tapered hz)

theorem roundedProfile_height (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered) (x : Ambient 2) :
    (roundedProfile tapered hn hz).height x = interpolant (roundedNodeHeight tapered) x :=
  nodalProfile_height _ _ _ x

theorem roundedProfile_height_node (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered) (i : NodeIndex) :
    (roundedProfile tapered hn hz).height (node i) =
      (r42RationalHeight (tapered (node i)) : ℝ) :=
  (roundedProfile_height tapered hn hz _).trans (interpolant_node _ _)

theorem roundedProfile_height_triangle (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered)
    {i : TriangleIndex} {x : Ambient 2} (hx : x ∈ triangleCell i) :
    (roundedProfile tapered hn hz).height x = triangleHeight (roundedNodeHeight tapered) i x :=
  (roundedProfile_height tapered hn hz _).trans (interpolant_eq_triangle _ hx)

theorem roundedProfile_height_outer (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered) (x : Ambient 2)
    (hx : x.ofLp 0 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 0 ∨
          x.ofLp 1 ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ x.ofLp 1) :
    (roundedProfile tapered hn hz).height x = 0 :=
  (roundedProfile_height tapered hn hz x).trans
    (interpolant_zero_of_outer _ (roundedNodeHeight_boundary tapered hz) x hx)

end ABG4.RoundedGenerator
