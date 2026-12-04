module

public import ABG4.RoundedGenerator
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section
namespace ABG4.OctadicWhitney
open Set Filter Harmonic PhysicalStage
open scoped Topology

/-- An anchored octadic square has integer offsets in the two intrinsic
coordinates. Level zero is used in the grid algebra; accepted squares
start at level one. -/
structure Square where
  level : ℕ
  index : Fin 2 → ℤ

theorem Square.ext_data {q r : Square} (hlevel : q.level = r.level) (hindex : q.index = r.index) : q = r := by
  cases q
  cases r
  cases hlevel
  cases hindex
  rfl

noncomputable def lower (origin : Ambient 2) (q : Square) (i : Fin 2) : ℝ :=
  origin.ofLp i + (q.index i : ℝ) * octadicScale q.level

noncomputable def upper (origin : Ambient 2) (q : Square) (i : Fin 2) : ℝ :=
  origin.ofLp i + ((q.index i : ℝ)+1) * octadicScale q.level

theorem upper_eq_lower_add_width (origin : Ambient 2) (q : Square) (i : Fin 2) :
    upper origin q i = lower origin q i + octadicScale q.level := by
  simp only [upper, lower]
  ring

def closedSquare (origin : Ambient 2) (q : Square) : Set (Ambient 2) :=
  {x | ∀ i : Fin 2, x.ofLp i ∈ Icc (lower origin q i) (upper origin q i)}

def openSquare (origin : Ambient 2) (q : Square) : Set (Ambient 2) :=
  {x | ∀ i : Fin 2, x.ofLp i ∈ Ioo (lower origin q i) (upper origin q i)}

theorem openSquare_subset_closedSquare (origin : Ambient 2) (q : Square) :
    openSquare origin q ⊆ closedSquare origin q := fun _ hx i => Ioo_subset_Icc_self (hx i)

theorem interior_closedSquare (origin : Ambient 2) (q : Square) :
    interior (closedSquare origin q) = openSquare origin q := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have hclosed : closedSquare origin q = e ⁻¹' (Set.univ.pi fun i => Icc (lower origin q i) (upper origin q i)) := by
    ext x
    change (∀ i, x.ofLp i ∈ Icc (lower origin q i) (upper origin q i)) ↔
      x.ofLp ∈ Set.univ.pi (fun i => Icc (lower origin q i) (upper origin q i))
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hopen : openSquare origin q = e ⁻¹' (Set.univ.pi fun i => Ioo (lower origin q i) (upper origin q i)) := by
    ext x
    change (∀ i, x.ofLp i ∈ Ioo (lower origin q i) (upper origin q i)) ↔
      x.ofLp ∈ Set.univ.pi (fun i => Ioo (lower origin q i) (upper origin q i))
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  rw [hclosed,hopen,← e.preimage_interior,interior_pi_set finite_univ]
  simp only [interior_Icc]

theorem openSquare_isOpen (origin : Ambient 2) (q : Square) : IsOpen (openSquare origin q) := by
  have h : openSquare origin q = ⋂ i : Fin 2, {x : Ambient 2 |
      x.ofLp i ∈ Ioo (lower origin q i) (upper origin q i)} := by
    ext x
    simp only [openSquare, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)

theorem openSquare_convex (origin : Ambient 2) (q : Square) : Convex ℝ (openSquare origin q) := by
  have h : openSquare origin q = ⋂ i : Fin 2, {x : Ambient 2 |
      x.ofLp i ∈ Ioo (lower origin q i) (upper origin q i)} := by
    ext x
    simp only [openSquare, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact convex_iInter fun i =>
    (convex_Ioo (lower origin q i) (upper origin q i)).affine_preimage
      (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) (𝕜 := ℝ) i).toAffineMap

noncomputable def lowerCorner (origin : Ambient 2) (q : Square) : Ambient 2 :=
  WithLp.toLp 2 fun i => lower origin q i

theorem lowerCorner_mem (origin : Ambient 2) (q : Square) : lowerCorner origin q ∈ closedSquare origin q := by
  intro i
  change lower origin q i ∈ Icc (lower origin q i) (upper origin q i)
  rw [upper_eq_lower_add_width]
  exact ⟨le_rfl, le_add_of_nonneg_right (octadicScale_pos _).le⟩

theorem dist_le_diameter {origin : Ambient 2} {q : Square} {x y : Ambient 2}
    (hx : x ∈ closedSquare origin q) (hy : y ∈ closedSquare origin q) :
    dist x y ≤ Real.sqrt 2 * octadicScale q.level := by
  have h (i : Fin 2) : dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ (octadicScale q.level)^2 := by
    rw [Real.dist_eq]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    apply abs_le.mpr
    have hx' := hx i
    have hy' := hy i
    rw [mem_Icc, upper_eq_lower_add_width] at hx' hy'
    exact ⟨by linarith only [hx'.1,hy'.2], by linarith only [hx'.2,hy'.1]⟩
  have hs : dist x y ^ 2 ≤ (Real.sqrt 2 * octadicScale q.level)^2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h 0, h 1]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (octadicScale_pos _).le)).mp hs

/-- The floor rule retains the usual half-open-cell assignment on the
grid lines themselves. -/
noncomputable def floorSquare (origin x : Ambient 2) (k : ℕ) : Square :=
  ⟨k, fun i => ⌊(x.ofLp i-origin.ofLp i)/octadicScale k⌋⟩

theorem floorSquare_halfOpen (origin x : Ambient 2) (k : ℕ) (i : Fin 2) :
    lower origin (floorSquare origin x k) i ≤ x.ofLp i ∧
    x.ofLp i < upper origin (floorSquare origin x k) i := by
  let w := octadicScale k
  let t := (x.ofLp i-origin.ofLp i)/w
  have hw : 0 < w := octadicScale_pos k
  have hl := (le_div_iff₀ hw).mp (Int.floor_le t)
  have hu := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one t)
  change origin.ofLp i + (⌊t⌋ : ℝ)*w ≤ x.ofLp i ∧
    x.ofLp i < origin.ofLp i + ((⌊t⌋ : ℝ)+1)*w
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

theorem mem_closed_floorSquare (origin x : Ambient 2) (k : ℕ) :
    x ∈ closedSquare origin (floorSquare origin x k) :=
  fun i => ⟨(floorSquare_halfOpen origin x k i).1, (floorSquare_halfOpen origin x k i).2.le⟩

/-- All grid lines of the admitted scales, in intrinsic coordinates. -/
def gridLines (origin : Ambient 2) : Set (Ambient 2) :=
  {x | ∃ (k : ℕ), 1 ≤ k ∧ ∃ (i : Fin 2) (m : ℤ),
    x.ofLp i = origin.ofLp i + (m : ℝ)*octadicScale k}

theorem mem_open_floorSquare {origin x : Ambient 2} {k : ℕ} (hk : 1 ≤ k)
    (h : x ∉ gridLines origin) : x ∈ openSquare origin (floorSquare origin x k) := by
  intro i
  have hi := floorSquare_halfOpen origin x k i
  exact ⟨hi.1.lt_of_ne (fun he => h ⟨k, hk, i, (floorSquare origin x k).index i, he.symm⟩), hi.2⟩

theorem floorSquare_eq_of_mem_open {origin x : Ambient 2} {q : Square}
    (hx : x ∈ openSquare origin q) : floorSquare origin x q.level = q := by
  obtain ⟨k, m⟩ := q
  refine Square.ext_data ?_ ?_
  · rfl
  funext i
  have h := hx i
  change origin.ofLp i + (m i : ℝ)*octadicScale k < x.ofLp i ∧
    x.ofLp i < origin.ofLp i + ((m i : ℝ)+1)*octadicScale k at h
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ (octadicScale_pos _)).mpr (by linarith only [h.1]),
    (div_lt_iff₀ (octadicScale_pos _)).mpr (by linarith only [h.2])⟩

def scaleFactor (k ℓ : ℕ) : ℤ := (8:ℤ)^(ℓ-k)

theorem scaleFactor_pos (k ℓ : ℕ) : 0 < scaleFactor k ℓ := by
  unfold scaleFactor
  positivity

theorem scaleFactor_mul_width {k ℓ : ℕ} (h : k ≤ ℓ) :
    (scaleFactor k ℓ : ℝ) * octadicScale ℓ = octadicScale k := by
  have hs := octadicScale_add (ℓ-k) k
  rw [Nat.sub_add_cancel h] at hs
  rw [hs, ← mul_assoc]
  have hcancel : (scaleFactor k ℓ : ℝ) * octadicScale (ℓ-k) = 1 := by
    simp only [scaleFactor, Int.cast_pow, Int.cast_ofNat, octadicScale]
    exact mul_inv_cancel₀ (by positivity)
  rw [hcancel, one_mul]

theorem width_antitone : Antitone octadicScale := by
  intro k ℓ h
  have hD : (1:ℤ) ≤ scaleFactor k ℓ := by have := scaleFactor_pos k ℓ; omega
  have hD' : (1:ℝ) ≤ scaleFactor k ℓ := by exact_mod_cast hD
  have hb := mul_le_mul_of_nonneg_right hD' (octadicScale_pos ℓ).le
  rwa [one_mul,scaleFactor_mul_width h] at hb

/-- The Euclidean quotient of the indices gives the ancestor even for
coordinates below the anchor. -/
def ancestor (q : Square) (k : ℕ) : Square :=
  ⟨k, fun i => q.index i / scaleFactor k q.level⟩

@[simp] theorem ancestor_self (q : Square) : ancestor q q.level = q := by
  cases q
  simp [ancestor, scaleFactor]

theorem ancestor_floorSquare (origin x : Ambient 2) {k ℓ : ℕ} (h : k ≤ ℓ) :
    ancestor (floorSquare origin x ℓ) k = floorSquare origin x k := by
  refine Square.ext_data ?_ ?_
  · rfl
  funext i
  let D := scaleFactor k ℓ
  have hD : 0 < D := scaleFactor_pos _ _
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  let u := x.ofLp i-origin.ofLp i
  have hf : u/octadicScale ℓ = (u/octadicScale k)*(D:ℝ) := by
    rw [← scaleFactor_mul_width h]
    change u/octadicScale ℓ = (u/((D:ℝ)*octadicScale ℓ))*(D:ℝ)
    field_simp [(octadicScale_pos ℓ).ne',hD'.ne']
  change ⌊u/octadicScale ℓ⌋ / D = ⌊u/octadicScale k⌋
  rw [hf, Int.mul_cast_floor_div_cancel_of_pos hD]

theorem closedSquare_subset_ancestor (origin : Ambient 2) {q : Square} {k : ℕ} (h : k ≤ q.level) :
    closedSquare origin q ⊆ closedSquare origin (ancestor q k) := by
  intro x hx i
  let D := scaleFactor k q.level
  let j := q.index i
  have hD : 0 < D := scaleFactor_pos _ _
  have hL : j / D * D ≤ j := Int.ediv_mul_le _ hD.ne'
  have hU : j+1 ≤ (j/D+1)*D := by
    have hh : j < (j/D+1)*D := (Int.ediv_lt_iff_lt_mul hD).mp (by omega)
    omega
  have hLR : ((j/D : ℤ):ℝ)*(D:ℝ) ≤ (j:ℝ) := by exact_mod_cast hL
  have hUR : (j:ℝ)+1 ≤ (((j/D : ℤ):ℝ)+1)*(D:ℝ) := by exact_mod_cast hU
  have hs := scaleFactor_mul_width h
  change (D:ℝ)*octadicScale q.level = octadicScale k at hs
  have lo := mul_le_mul_of_nonneg_right hLR (octadicScale_pos q.level).le
  have up := mul_le_mul_of_nonneg_right hUR (octadicScale_pos q.level).le
  rw [mul_assoc, hs] at lo
  rw [mul_assoc, hs] at up
  have hx' := hx i
  change origin.ofLp i + (j:ℝ)*octadicScale q.level ≤ x.ofLp i ∧
    x.ofLp i ≤ origin.ofLp i + ((j:ℝ)+1)*octadicScale q.level at hx'
  change origin.ofLp i + ((j/D : ℤ):ℝ)*octadicScale k ≤ x.ofLp i ∧
    x.ofLp i ≤ origin.ofLp i + (((j/D : ℤ):ℝ)+1)*octadicScale k
  exact ⟨by linarith only [lo,hx'.1], by linarith only [up,hx'.2]⟩

/-- Every point of the closed square is at distance at least ten times the
three-dimensional diagonal of its width from the facet complement. -/
def Admissible (origin : Ambient 2) (V : Set (Ambient 2)) (q : Square) : Prop :=
  1 ≤ q.level ∧ ∀ x ∈ closedSquare origin q, ∀ y ∉ V,
    10*Real.sqrt 3*octadicScale q.level ≤ dist x y

/-- A maximal accepted square has no strictly coarser accepted ancestor. -/
def Maximal (origin : Ambient 2) (V : Set (Ambient 2)) (q : Square) : Prop :=
  Admissible origin V q ∧ ∀ k < q.level, ¬ Admissible origin V (ancestor q k)

theorem Admissible.subset {origin : Ambient 2} {V : Set (Ambient 2)} {q : Square}
    (h : Admissible origin V q) : closedSquare origin q ⊆ V := by
  intro x hx
  by_contra ho
  have hh := h.2 x hx x ho
  rw [dist_self] at hh
  have hp : 0 < 10*Real.sqrt 3*octadicScale q.level :=
    mul_pos (by positivity) (octadicScale_pos _)
  exact (not_lt_of_ge hh) hp

theorem Admissible.width_le_eighth {origin : Ambient 2} {V : Set (Ambient 2)} {q : Square}
    (h : Admissible origin V q) : octadicScale q.level ≤ 1/8 :=
  (width_antitone h.1).trans (by norm_num [octadicScale])

theorem width_tendsto_zero : Tendsto octadicScale atTop (𝓝 (0:ℝ)) := by
  have h : octadicScale = (fun n : ℕ => ((8:ℝ)⁻¹)^n) := by
    funext n
    simp only [octadicScale, inv_pow]
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem exists_admissible_floor (origin : Ambient 2) {V : Set (Ambient 2)} (hV : IsOpen V)
    {x : Ambient 2} (hx : x ∈ V) : ∃ k, Admissible origin V (floorSquare origin x k) := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hlim : Tendsto (fun k => (Real.sqrt 2 + 10*Real.sqrt 3)*octadicScale k) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using width_tendsto_zero.const_mul (Real.sqrt 2 + 10*Real.sqrt 3)
  have hsmall := hlim.eventually_lt tendsto_const_nhds hr
  obtain ⟨k,hk,hk₁⟩ := (hsmall.and (eventually_ge_atTop (1:ℕ))).exists
  refine ⟨k,hk₁,?_⟩
  intro z hz y hy
  have hy' : r ≤ dist x y := by
    by_contra! hlt
    exact hy (hball (Metric.mem_ball.mpr (by rwa [dist_comm])))
  have hz' := dist_le_diameter (mem_closed_floorSquare origin x k) hz
  have htri := dist_triangle x z y
  rw [add_mul] at hk
  change 10*Real.sqrt 3*octadicScale k ≤ dist z y
  change dist x z ≤ Real.sqrt 2*octadicScale k at hz'
  linarith only [hy',hz',htri,hk]

/-- The first accepted floor square is maximal. The floor quotient rule
identifies every one of its coarser ancestors exactly. -/
theorem exists_maximal_floor (origin : Ambient 2) {V : Set (Ambient 2)} (hV : IsOpen V)
    {x : Ambient 2} (hx : x ∈ V) : ∃ k, Maximal origin V (floorSquare origin x k) := by
  classical
  let ex := exists_admissible_floor origin hV hx
  refine ⟨Nat.find ex, Nat.find_spec ex, fun k hk hg => ?_⟩
  change k < Nat.find ex at hk
  rw [ancestor_floorSquare origin x hk.le] at hg
  exact Nat.find_min ex hk hg

theorem maximal_closed_cover (origin : Ambient 2) {V : Set (Ambient 2)} (hV : IsOpen V)
    {x : Ambient 2} (hx : x ∈ V) : ∃ q, Maximal origin V q ∧ x ∈ closedSquare origin q := by
  obtain ⟨k,hk⟩ := exists_maximal_floor origin hV hx
  exact ⟨_, hk, mem_closed_floorSquare origin x k⟩

theorem maximal_open_cover (origin : Ambient 2) {V : Set (Ambient 2)} (hV : IsOpen V)
    {x : Ambient 2} (hx : x ∈ V) (hgrid : x ∉ gridLines origin) :
    ∃ q, Maximal origin V q ∧ x ∈ openSquare origin q := by
  obtain ⟨k,hk⟩ := exists_maximal_floor origin hV hx
  exact ⟨_, hk, mem_open_floorSquare hk.1.1 hgrid⟩

private theorem eq_of_maximal_overlap {origin : Ambient 2} {V : Set (Ambient 2)} {q r : Square}
    (hq : Maximal origin V q) (hr : Maximal origin V r) {x : Ambient 2}
    (hx : x ∈ openSquare origin q) (hy : x ∈ openSquare origin r) (h : q.level ≤ r.level) : q = r := by
  have eq : ancestor r q.level = q := by
    rw [← floorSquare_eq_of_mem_open hy, ancestor_floorSquare origin x h, floorSquare_eq_of_mem_open hx]
  by_cases he : q.level = r.level
  · simpa only [he, ancestor_self] using eq.symm
  · exact (hr.2 _ (h.lt_of_ne he) (eq.symm ▸ hq.1)).elim

theorem maximal_open_disjoint {origin : Ambient 2} {V : Set (Ambient 2)} {q r : Square}
    (hq : Maximal origin V q) (hr : Maximal origin V r) (hne : q ≠ r) :
    Disjoint (openSquare origin q) (openSquare origin r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases le_total q.level r.level with h | h
  · exact hne (eq_of_maximal_overlap hq hr hx hy h)
  · exact hne (eq_of_maximal_overlap hr hq hy hx h).symm

theorem maximal_interiors_disjoint {origin : Ambient 2} {V : Set (Ambient 2)} {q r : Square}
    (hq : Maximal origin V q) (hr : Maximal origin V r) (hne : q ≠ r) :
    Disjoint (interior (closedSquare origin q)) (interior (closedSquare origin r)) := by
  rw [interior_closedSquare,interior_closedSquare]
  exact maximal_open_disjoint hq hr hne

theorem finite_admissible_level (origin : Ambient 2) {V : Set (Ambient 2)}
    (hV : Bornology.IsBounded V) (k : ℕ) :
    {q : Square | q.level = k ∧ Admissible origin V q}.Finite := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall origin).mp hV
  let M : ℤ := ⌈R/octadicScale k⌉
  let B : Set ℤ := Icc (-M) M
  let _ : Finite B := (finite_Icc (-M) M).to_subtype
  apply (finite_range (fun f : Fin 2 → B => (⟨k, fun j => (f j).val⟩ : Square))).subset
  rintro ⟨l,i⟩ ⟨hl,hg⟩
  change l = k at hl
  subst l
  let q : Square := ⟨k,i⟩
  have hc : ‖lowerCorner origin q - origin‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hR (hg.subset (lowerCorner_mem origin q))
  refine ⟨fun j => ⟨i j, ?_⟩, rfl⟩
  have hp := PiLp.norm_apply_le (lowerCorner origin q - origin) j
  change ‖(lowerCorner origin q - origin).ofLp j‖ ≤ _ at hp
  have eq : (lowerCorner origin q - origin).ofLp j = (i j : ℝ)*octadicScale k := by
    change origin.ofLp j + (i j : ℝ)*octadicScale k - origin.ofLp j = _
    ring
  rw [eq, Real.norm_eq_abs, abs_mul, abs_of_pos (octadicScale_pos _)] at hp
  have hupper := (le_div_iff₀ (octadicScale_pos k)).mpr (hp.trans hc)
  have hm : R/octadicScale k ≤ M := Int.le_ceil _
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hupper.trans hm)
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem finite_maximal_level (origin : Ambient 2) {V : Set (Ambient 2)}
    (hV : Bornology.IsBounded V) (k : ℕ) :
    {q : Square | q.level = k ∧ Maximal origin V q}.Finite :=
  (finite_admissible_level origin hV k).subset fun _ h => ⟨h.1,h.2.1⟩

noncomputable def squareCenter (origin : Ambient 2) (q : Square) : Ambient 2 :=
  WithLp.toLp 2 fun i => lower origin q i + octadicScale q.level/2

theorem squareCenter_mem_open (origin : Ambient 2) (q : Square) :
    squareCenter origin q ∈ openSquare origin q := by
  intro i
  change lower origin q i < lower origin q i + octadicScale q.level/2 ∧
    lower origin q i + octadicScale q.level/2 < upper origin q i
  rw [upper_eq_lower_add_width]
  have hw := octadicScale_pos q.level
  exact ⟨by linarith, by linarith⟩

theorem openSquare_connected (origin : Ambient 2) (q : Square) : IsConnected (openSquare origin q) :=
  ⟨⟨_,squareCenter_mem_open origin q⟩, (openSquare_convex origin q).isPreconnected⟩

/-- Placement of the child in the intrinsic coordinates of a parent
facet, before applying the parent's oriented frame. -/
noncomputable def intrinsicPlacement (origin : Ambient 2) (q : Square) : OctadicPlacement :=
  ⟨planeEmbed (squareCenter origin q), LinearIsometryEquiv.refl ℝ (Ambient 3), q.level⟩

theorem intrinsicPlacement_width (origin : Ambient 2) (q : Square) :
    octadicScale (intrinsicPlacement origin q).exponent = ((8:ℝ)^q.level)⁻¹ := rfl

theorem intrinsicWindow_projection {origin : Ambient 2} {q : Square} {z : Ambient 3}
    (hz : z ∈ (intrinsicPlacement origin q).chart '' SixFaces.horizontalPyramid) :
    dropLast z ∈ openSquare origin q := by
  obtain ⟨x,hx,rfl⟩ := hz
  intro j
  have hj := hx j
  have habs : |x.ofLp j.castSucc| < 1/2 := by
    linarith only [hj, abs_nonneg (x.ofLp 2)]
  obtain ⟨hlo,hhi⟩ := abs_lt.mp habs
  have w := octadicScale_pos q.level
  have lo := mul_lt_mul_of_pos_left hlo w
  have hi := mul_lt_mul_of_pos_left hhi w
  have hcoord : (dropLast ((intrinsicPlacement origin q).chart x)).ofLp j =
      lower origin q j + octadicScale q.level/2 + octadicScale q.level*x.ofLp j.castSucc := by
    change (planeEmbed (squareCenter origin q)).ofLp j.castSucc +
      octadicScale q.level*x.ofLp j.castSucc = _
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter origin q).ofLp 0 j.castSucc +
      octadicScale q.level*x.ofLp j.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl
  rw [mem_Ioo, hcoord, upper_eq_lower_add_width]
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

theorem intrinsicWindow_height {origin : Ambient 2} {q : Square} {z : Ambient 3}
    (hz : z ∈ (intrinsicPlacement origin q).chart '' SixFaces.horizontalPyramid) :
    |z.ofLp 2| ≤ octadicScale q.level/10 := by
  obtain ⟨x,hx,rfl⟩ := hz
  have h := hx (0 : Fin 2)
  have ha : |x.ofLp 2| ≤ 1/10 := by
    linarith only [h, abs_nonneg (x.ofLp (0 : Fin 2).castSucc)]
  have hz : ((intrinsicPlacement origin q).chart x).ofLp 2 = octadicScale q.level*x.ofLp 2 := by
    change (planeEmbed (squareCenter origin q)).ofLp 2 + octadicScale q.level*x.ofLp 2 = _
    have hv : (planeEmbed (squareCenter origin q)).ofLp 2 = 0 := by
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter origin q).ofLp 0 (Fin.last 2) = 0
      exact Fin.snoc_last _ _
    rw [hv,zero_add]
  rw [hz,abs_mul,abs_of_pos (octadicScale_pos _),div_eq_mul_inv]
  simpa only [one_div] using mul_le_mul_of_nonneg_left ha (octadicScale_pos _).le

/-- In one oriented facet frame, distinct maximal Whitney squares have
disjoint physical child-pyramid windows. -/
theorem sameFacet_windows_disjoint {origin : Ambient 2} {V : Set (Ambient 2)} {q r : Square}
    (hq : Maximal origin V q) (hr : Maximal origin V r) (hne : q ≠ r)
    (frame : Ambient 3 → Ambient 3) (hf : Function.Injective frame) :
    Disjoint (frame '' ((intrinsicPlacement origin q).chart '' SixFaces.horizontalPyramid))
      (frame '' ((intrinsicPlacement origin r).chart '' SixFaces.horizontalPyramid)) := by
  apply disjoint_image_of_injective hf
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (maximal_open_disjoint hq hr hne)
    (intrinsicWindow_projection hx) (intrinsicWindow_projection hy)

def point (u v : ℝ) : Ambient 2 := WithLp.toLp 2 (fun i => if i=0 then u else v)

@[simp] private theorem point_fst (u v : ℝ) : (point u v).ofLp 0 = u := rfl
@[simp] private theorem point_snd (u v : ℝ) : (point u v).ofLp 1 = v := rfl

private theorem continuous_point {X : Type*} [TopologicalSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => point (u x) (v x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by fin_cases i; exact hu; exact hv

/-- Vertical embedding on the lifted affine graph of one parent facet. -/
def graphLift (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc x.ofLp (f x))

@[simp] theorem dropLast_graphLift (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    dropLast (graphLift f x) = x := by
  apply WithLp.ofLp_injective
  funext j
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) j.castSucc = x.ofLp j
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem graphLift_0 (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    (graphLift f x).ofLp 0 = x.ofLp 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) (0 : Fin 2).castSucc = x.ofLp 0
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem graphLift_1 (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    (graphLift f x).ofLp 1 = x.ofLp 1 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) (1 : Fin 2).castSucc = x.ofLp 1
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem graphLift_2 (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    (graphLift f x).ofLp 2 = f x := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp (f x) (Fin.last 2) = f x
  exact Fin.snoc_last _ _

section Flatten

variable (f : Ambient 2 →ᵃ[ℝ] ℝ)

def slopeX : ℝ := f.linear (point 1 0)
def slopeY : ℝ := f.linear (point 0 1)

private theorem affine_difference (x y : Ambient 2) : f x-f y =
    slopeX f * (x.ofLp 0-y.ofLp 0) + slopeY f * (x.ofLp 1-y.ofLp 1) := by
  have lin (z : Ambient 2) : f.linear z = slopeX f*z.ofLp 0 + slopeY f*z.ofLp 1 := by
    have h : z = z.ofLp 0 • point 1 0 + z.ofLp 1 • point 0 1 := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> simp
    conv_lhs => rw [h]
    simp only [map_add, map_smul, smul_eq_mul, slopeX, slopeY]
    ring
  have aff (z : Ambient 2) : f z = slopeX f*z.ofLp 0 + slopeY f*z.ofLp 1 + f 0 := by
    simpa only [vadd_eq_add, add_zero, lin] using f.map_vadd (0 : Ambient 2) z
  rw [aff x, aff y]
  ring

def firstNormSq : ℝ := 1+(slopeX f)^2
noncomputable def secondNormSq : ℝ := 1+(slopeY f)^2/firstNormSq f
noncomputable def shear : ℝ := slopeX f*slopeY f/firstNormSq f
noncomputable def firstNorm : ℝ := Real.sqrt (firstNormSq f)
noncomputable def secondNorm : ℝ := Real.sqrt (secondNormSq f)

private theorem firstNormSq_pos : 0 < firstNormSq f := by unfold firstNormSq; positivity
private theorem secondNormSq_pos : 0 < secondNormSq f := by
  unfold secondNormSq
  have hx := firstNormSq_pos f
  positivity

private theorem firstNorm_pos : 0 < firstNorm f := Real.sqrt_pos_of_pos (firstNormSq_pos f)
private theorem secondNorm_pos : 0 < secondNorm f := Real.sqrt_pos_of_pos (secondNormSq_pos f)

noncomputable def flattenPoint (x : Ambient 2) : Ambient 2 :=
  point (firstNorm f*(x.ofLp 0 + shear f*x.ofLp 1)) (secondNorm f*x.ofLp 1)

noncomputable def liftPoint (x : Ambient 2) : Ambient 2 :=
  point (x.ofLp 0/firstNorm f - shear f*(x.ofLp 1/secondNorm f)) (x.ofLp 1/secondNorm f)

/-- The exact change from projected to intrinsic facet coordinates. Its
triangular linear part has two positive diagonal entries. -/
noncomputable def flatten : Ambient 2 ≃ₜ Ambient 2 where
  toFun := flattenPoint f
  invFun := liftPoint f
  left_inv := by
    intro x
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change (liftPoint f (flattenPoint f x)).ofLp 0 = x.ofLp 0
      simp only [flattenPoint, liftPoint, point_fst, point_snd]
      field_simp [(firstNorm_pos f).ne',(secondNorm_pos f).ne']; ring
    · change (liftPoint f (flattenPoint f x)).ofLp 1 = x.ofLp 1
      simp only [flattenPoint, liftPoint, point_snd]
      field_simp [(secondNorm_pos f).ne']
  right_inv := by
    intro x
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · change (flattenPoint f (liftPoint f x)).ofLp 0 = x.ofLp 0
      simp only [flattenPoint, liftPoint, point_fst, point_snd]
      field_simp [(firstNorm_pos f).ne',(secondNorm_pos f).ne']; ring
    · change (flattenPoint f (liftPoint f x)).ofLp 1 = x.ofLp 1
      simp only [flattenPoint, liftPoint, point_snd]
      field_simp [(secondNorm_pos f).ne']
  continuous_toFun := by
    apply continuous_point
    · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)))
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  continuous_invFun := by
    apply continuous_point
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).div_const _).sub
        (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).div_const _))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).div_const _

private theorem distSq_flatten (x y : Ambient 2) :
    dist (graphLift f x) (graphLift f y)^2 = dist (flatten f x) (flatten f y)^2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [graphLift_0, graphLift_1, graphLift_2, Real.dist_eq, sq_abs]
  rw [affine_difference]
  let u := x.ofLp 0-y.ofLp 0
  let v := x.ofLp 1-y.ofLp 1
  have he₀ : (flatten f x).ofLp 0-(flatten f y).ofLp 0 = firstNorm f*(u+shear f*v) := by
    change (flattenPoint f x).ofLp 0-(flattenPoint f y).ofLp 0 = _
    simp only [flattenPoint, point_fst, u, v]
    ring
  have he₁ : (flatten f x).ofLp 1-(flatten f y).ofLp 1 = secondNorm f*v := by
    change (flattenPoint f x).ofLp 1-(flattenPoint f y).ofLp 1 = _
    simp only [flattenPoint, point_snd, v]
    ring
  rw [he₀, he₁, mul_pow, mul_pow, firstNorm, secondNorm,
    Real.sq_sqrt (firstNormSq_pos f).le, Real.sq_sqrt (secondNormSq_pos f).le]
  change u^2+v^2+(slopeX f*u+slopeY f*v)^2 =
    firstNormSq f*(u+shear f*v)^2+secondNormSq f*v^2
  let S := firstNormSq f
  have hS : S = 1+(slopeX f)^2 := rfl
  have h : S ≠ 0 := (firstNormSq_pos f).ne'
  change u^2+v^2+(slopeX f*u+slopeY f*v)^2 =
    S*(u+(slopeX f*slopeY f/S)*v)^2+(1+(slopeY f)^2/S)*v^2
  field_simp [h]
  rw [hS]
  ring

/-- Pulling the lifted facet back by its exact planar flattening preserves
Euclidean distance, so Whitney clearance is measured in the facet plane. -/
theorem graphLift_flatten_symm_isometry : Isometry (fun x => graphLift f ((flatten f).symm x)) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [Homeomorph.apply_symm_apply] using distSq_flatten f ((flatten f).symm x) ((flatten f).symm y)

theorem graphLift_dist_le {L : ℝ} (hL : ∀ x y, |f x-f y| ≤ L*dist x y) (x y : Ambient 2) :
    dist (graphLift f x) (graphLift f y) ≤ Real.sqrt (1+L^2)*dist x y := by
  have hnorm : (0:ℝ) ≤ 1+L^2 := by positivity
  have h : dist (graphLift f x) (graphLift f y)^2 = dist x y^2 + |f x-f y|^2 := by
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_three,Fin.sum_univ_two]
    simp only [graphLift_0,graphLift_1,graphLift_2,Real.dist_eq]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hL x y) 2
  rw [mul_pow] at hs
  rw [h,mul_pow,Real.sq_sqrt hnorm]
  nlinarith only [hs]

end Flatten

section ActualFacets
open RoundedGenerator

def markedCell (i : FacetIndex) : Set (Ambient 2) := profileCell (.inl i)

noncomputable def markedHeight (h : NodeIndex → ℝ) (i : FacetIndex) : Ambient 2 →ᵃ[ℝ] ℝ :=
  profileAffineHeight h (.inl i)

noncomputable def ringPoint (r : Fin 4) (p q : ℝ) : Ambient 2 :=
  if r = 0 then point p q else if r = 1 then point (-q) p else
  if r = 2 then point (-p) (-q) else point q (-p)

@[simp] theorem ringP_ringPoint (r : Fin 4) (p q : ℝ) : ringP r (ringPoint r p q) = p := by
  fin_cases r <;> simp [ringPoint, ringP, xCoord, yCoord]

@[simp] theorem ringQ_ringPoint (r : Fin 4) (p q : ℝ) : ringQ r (ringPoint r p q) = q := by
  fin_cases r <;> simp [ringPoint, ringQ, xCoord, yCoord]

/-- The first corner of each central triangle and the lower diagonal
endpoint of each ring triangle, both in the projected cell coordinates. -/
noncomputable def markedVertex : FacetIndex → Ambient 2
  | .inl i => triangleVertex i 0
  | .inr i => ringPoint i.1 (Certificate.c : ℝ) (-(Certificate.c : ℝ))

private theorem edge_half : (Certificate.c : ℝ) < 1/2 := by
  norm_num [Certificate.c, Certificate.a, Certificate.w]

private theorem edge_pos : 0 < (Certificate.c : ℝ) := by
  norm_num [Certificate.c, Certificate.a, Certificate.w]

theorem markedVertex_mem (i : FacetIndex) : markedVertex i ∈ markedCell i := by
  rcases i with i | ⟨r,b⟩
  · exact triangleVertex_mem i 0
  · rcases b with _ | _ <;>
      simp [markedVertex, markedCell, profileCell, ringCell, ringDiagonal, edge_pos.le] <;>
      norm_num [Certificate.c, Certificate.a, Certificate.w]

private theorem ringCell_compact (i : Fin 4 × Bool) : IsCompact (ringCell i) := by
  apply Metric.isCompact_of_isClosed_isBounded (ringCell_closed i)
  apply (Metric.isBounded_closedBall (x := (0 : Ambient 2)) (r := 1)).subset
  intro x hx
  obtain ⟨r,b⟩ := i
  have hp : |ringP r x| ≤ 1/2 := by
    rw [abs_of_nonneg (edge_pos.le.trans hx.1)]
    exact hx.2.1
  have hq : |ringQ r x| ≤ 1/2 := (abs_le.mpr ⟨hx.2.2.1,hx.2.2.2.1⟩).trans hx.2.1
  have hcoord (j : Fin 2) : |x.ofLp j| ≤ 1/2 := by
    fin_cases r <;> fin_cases j <;> first
      | simpa [ringP, xCoord, yCoord] using hp
      | simpa [ringQ, xCoord, yCoord] using hq
  have hnorm (j : Fin 2) : ‖x.ofLp j‖^2 ≤ (1/2:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  linarith only [hnorm 0,hnorm 1]

theorem markedCell_compact (i : FacetIndex) : IsCompact (markedCell i) := by
  rcases i with i | i
  · change IsCompact (triangleCell i)
    rw [triangleCell_eq_convexHull]
    exact (finite_range _).isCompact_convexHull ℝ
  · exact ringCell_compact i

private theorem triangle_interior_nonempty (i : TriangleIndex) : (interior (triangleCell i)).Nonempty := by
  obtain ⟨i,j,b⟩ := i
  let u := cellCoordinate 0 i
  let v := cellCoordinate 1 j
  let S : Set (Ambient 2) := {x | u x ∈ Ioo 0 1 ∧ v x ∈ Ioo 0 1 ∧
    if b then v x < u x else u x < v x}
  have hcU : Continuous u := u.continuous_of_finiteDimensional
  have hcV : Continuous v := v.continuous_of_finiteDimensional
  have hopen : IsOpen S := by
    cases b
    · exact (isOpen_Ioo.preimage hcU).inter ((isOpen_Ioo.preimage hcV).inter (isOpen_lt hcU hcV))
    · exact (isOpen_Ioo.preimage hcU).inter ((isOpen_Ioo.preimage hcV).inter (isOpen_lt hcV hcU))
  have hsubset : S ⊆ triangleCell (i,j,b) := by
    intro x hx
    refine ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1, ?_⟩
    cases b <;> exact hx.2.2.le
  let τ := (Certificate.tau:ℝ)
  let c := (Certificate.c:ℝ)
  let probe (a b : ℝ) := point (τ*((i.val:ℝ)+a)-c) (τ*((j.val:ℝ)+b)-c)
  have ht : 0 < τ := by norm_num [τ, Certificate.tau, Certificate.eps, Certificate.delta]
  have he₀ (a b : ℝ) : u (probe a b) = a := by
    change cellCoordinate 0 i (probe a b) = a
    rw [cellCoordinate_apply,meshCoordinate_apply]
    change (τ*((i.val:ℝ)+a)-c+c)/τ-(i.val:ℝ) = a
    field_simp [ht.ne']
    ring
  have he₁ (a b : ℝ) : v (probe a b) = b := by
    change cellCoordinate 1 j (probe a b) = b
    rw [cellCoordinate_apply,meshCoordinate_apply]
    change (τ*((j.val:ℝ)+b)-c+c)/τ-(j.val:ℝ) = b
    field_simp [ht.ne']
    ring
  let x := if b then probe (2/3) (1/3) else probe (1/3) (2/3)
  have hx : x ∈ S := by
    cases b <;> simp [x, S, he₀, he₁] <;> norm_num
  exact ⟨x, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hx) hsubset)⟩

private theorem ring_interior_nonempty (i : Fin 4 × Bool) : (interior (ringCell i)).Nonempty := by
  obtain ⟨r,b⟩ := i
  let c := (Certificate.c:ℝ)
  let S : Set (Ambient 2) := {x | c < ringP r x ∧ ringP r x < 1/2 ∧
    -ringP r x < ringQ r x ∧ ringQ r x < ringP r x ∧
    if b then ringDiagonal r x < 0 else 0 < ringDiagonal r x}
  let coord (j : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j
  have hp : Continuous (ringP r) := by
    fin_cases r
    · exact coord 0
    · exact coord 1
    · exact (coord 0).neg
    · exact (coord 1).neg
  have hq : Continuous (ringQ r) := by
    fin_cases r
    · exact coord 1
    · exact (coord 0).neg
    · exact (coord 1).neg
    · exact coord 0
  have hd : Continuous (ringDiagonal r) :=
    (hq.sub (continuous_const.mul (hp.sub continuous_const))).add continuous_const
  have hopen : IsOpen S := by
    cases b
    · exact (isOpen_lt continuous_const hp).inter ((isOpen_lt hp continuous_const).inter
        ((isOpen_lt hp.neg hq).inter ((isOpen_lt hq hp).inter (isOpen_lt continuous_const hd))))
    · exact (isOpen_lt continuous_const hp).inter ((isOpen_lt hp continuous_const).inter
        ((isOpen_lt hp.neg hq).inter ((isOpen_lt hq hp).inter (isOpen_lt hd continuous_const))))
  have hsubset : S ⊆ ringCell (r,b) := by
    intro x hx
    refine ⟨hx.1.le,hx.2.1.le,hx.2.2.1.le,hx.2.2.2.1.le,?_⟩
    cases b <;> exact hx.2.2.2.2.le
  let p := (c+1/2)/2
  let d := (1/2-c)/2
  have hc : c < 1/2 := edge_half
  have hc₀ : 0 < c := edge_pos
  have hp₁ : c < p := by dsimp [p]; linarith only [hc]
  have hp₂ : p < 1/2 := by dsimp [p]; linarith only [hc]
  have hd₁ : -p < d := by dsimp [p,d]; linarith
  have hd₂ : d < p := by dsimp [p,d]; linarith only [hc₀]
  let q := if b then (d-p)/2 else (d+p)/2
  have hq₁ : -p < q := by cases b <;> simp only [q, ite_true, ite_false, Bool.false_eq_true] <;> linarith
  have hq₂ : q < p := by cases b <;> simp only [q, ite_true, ite_false, Bool.false_eq_true] <;> linarith
  have hdiag : ringDiagonal r (ringPoint r p q) = q-d := by
    rw [ringDiagonal, ringP_ringPoint,ringQ_ringPoint]
    change q - ((1/2+c)/(1/2-c))*(p-c) + c = q-d
    have h : (1/2:ℝ)-c ≠ 0 := (sub_pos.mpr hc).ne'
    have hp' : p-c = (1/2-c)/2 := by dsimp only [p]; ring
    have hc' : ((1/2+c)/(1/2-c))*((1/2-c)/2) = (1/2+c)/2 := by
      rw [← mul_div_assoc,div_mul_cancel₀ _ h]
    rw [hp',hc']
    dsimp only [d]
    ring
  have hx : ringPoint r p q ∈ S := by
    change c < ringP r (ringPoint r p q) ∧ ringP r (ringPoint r p q) < 1/2 ∧
      -ringP r (ringPoint r p q) < ringQ r (ringPoint r p q) ∧
      ringQ r (ringPoint r p q) < ringP r (ringPoint r p q) ∧
      if b then ringDiagonal r (ringPoint r p q) < 0 else 0 < ringDiagonal r (ringPoint r p q)
    rw [ringP_ringPoint,ringQ_ringPoint,hdiag]
    refine ⟨hp₁,hp₂,hq₁,hq₂,?_⟩
    cases b <;> simp only [q, ite_true, ite_false, Bool.false_eq_true] <;> linarith only [hd₁,hd₂]
  exact ⟨_,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hx) hsubset)⟩

theorem markedCell_interior_nonempty (i : FacetIndex) : (interior (markedCell i)).Nonempty := by
  rcases i with i | i
  · exact triangle_interior_nonempty i
  · exact ring_interior_nonempty i

/-- Interior of the actual marked triangle or ring facet in its intrinsic
Euclidean coordinates. Exterior half-plane indices never enter this definition. -/
noncomputable def facetInterior (h : NodeIndex → ℝ) (i : FacetIndex) : Set (Ambient 2) :=
  (flatten (markedHeight h i)) '' interior (markedCell i)

noncomputable def facetAnchor (h : NodeIndex → ℝ) (i : FacetIndex) : Ambient 2 :=
  flatten (markedHeight h i) (markedVertex i)

theorem facetInterior_open (h : NodeIndex → ℝ) (i : FacetIndex) : IsOpen (facetInterior h i) :=
  (flatten (markedHeight h i)).isOpenMap _ isOpen_interior

theorem facetInterior_bounded (h : NodeIndex → ℝ) (i : FacetIndex) : Bornology.IsBounded (facetInterior h i) :=
  ((markedCell_compact i).image (flatten (markedHeight h i)).continuous).isBounded.subset
    (image_mono interior_subset)

/-- A concrete local catalog for every marked face of the R42 cellulation.
Taking `h = roundedNodeHeight tapered` gives the catalog for the rounded profile. -/
def facetCatalog (h : NodeIndex → ℝ) (i : FacetIndex) : Set Square :=
  {q | Maximal (facetAnchor h i) (facetInterior h i) q}

theorem facetCatalog_nonempty (h : NodeIndex → ℝ) (i : FacetIndex) : (facetCatalog h i).Nonempty := by
  obtain ⟨x,hx⟩ : (facetInterior h i).Nonempty := (markedCell_interior_nonempty i).image _
  obtain ⟨q,hq,_⟩ := maximal_closed_cover (facetAnchor h i) (facetInterior_open h i) hx
  exact ⟨q,hq⟩

theorem facetCatalog_finite_level (h : NodeIndex → ℝ) (i : FacetIndex) (k : ℕ) :
    {q | q.level = k ∧ q ∈ facetCatalog h i}.Finite :=
  finite_maximal_level _ (facetInterior_bounded h i) k

/-- The complete child alphabet at a fixed relative level is finite even
when the facet mark is retained as part of the label. -/
theorem markedCatalog_finite_level (h : NodeIndex → ℝ) (k : ℕ) :
    {p : FacetIndex × Square | p.2.level = k ∧ p.2 ∈ facetCatalog h p.1}.Finite := by
  have hf (i : FacetIndex) := (facetCatalog_finite_level h i k).image (Prod.mk i)
  refine (finite_univ.biUnion fun (i : FacetIndex) _ => hf i).subset ?_
  rintro ⟨i,q⟩ hq
  exact mem_iUnion₂.mpr ⟨i,mem_univ i,⟨q,hq,rfl⟩⟩

theorem facetCatalog_open_cover (h : NodeIndex → ℝ) (i : FacetIndex) {x : Ambient 2}
    (hx : x ∈ facetInterior h i) (hline : x ∉ gridLines (facetAnchor h i)) :
    ∃ q ∈ facetCatalog h i, x ∈ openSquare (facetAnchor h i) q :=
  maximal_open_cover _ (facetInterior_open h i) hx hline

theorem facetCatalog_disjoint (h : NodeIndex → ℝ) (i : FacetIndex) {q r : Square}
    (hq : q ∈ facetCatalog h i) (hr : r ∈ facetCatalog h i) (hne : q ≠ r) :
    Disjoint (openSquare (facetAnchor h i) q) (openSquare (facetAnchor h i) r) :=
  maximal_open_disjoint hq hr hne

/-- The marked vertex is the point of zero offset, and the square center
lies on the actual affine lift of the interior of its marked cell. -/
theorem catalog_center_in_parent_facet (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ facetCatalog h i) :
    (flatten (markedHeight h i)).symm (squareCenter (facetAnchor h i) q) ∈ interior (markedCell i) := by
  have hx := squareCenter_mem_open (facetAnchor h i) q
  obtain ⟨x,hi,he⟩ := hq.1.subset (openSquare_subset_closedSquare _ _ hx)
  rw [← he,Homeomorph.symm_apply_apply]
  exact hi

/-- The clearance inequality is exactly the lifted Euclidean distance
from the closed Whitney square to the complement of the parent facet. -/
theorem facetCatalog_clearance (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ facetCatalog h i) {x y : Ambient 2}
    (hx : x ∈ closedSquare (facetAnchor h i) q) (hy : y ∉ facetInterior h i) :
    10*Real.sqrt 3*octadicScale q.level ≤
      dist (graphLift (markedHeight h i) ((flatten (markedHeight h i)).symm x))
        (graphLift (markedHeight h i) ((flatten (markedHeight h i)).symm y)) := by
  rw [(graphLift_flatten_symm_isometry (markedHeight h i)).dist_eq x y]
  exact hq.1.2 x hx y hy

theorem facetCatalog_projected_clearance (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square} {L : ℝ}
    (hL : ∀ x y, |markedHeight h i x - markedHeight h i y| ≤ L*dist x y)
    (hq : q ∈ facetCatalog h i) {x y : Ambient 2}
    (hx : x ∈ closedSquare (facetAnchor h i) q) (hy : y ∉ interior (markedCell i)) :
    10*Real.sqrt 3*octadicScale q.level ≤
      Real.sqrt (1+L^2)*dist ((flatten (markedHeight h i)).symm x) y := by
  have hnot : flatten (markedHeight h i) y ∉ facetInterior h i := by
    rintro ⟨z,hz,he⟩
    exact hy ((flatten (markedHeight h i)).injective he ▸ hz)
  have hl := facetCatalog_clearance h i hq hx hnot
  rw [Homeomorph.symm_apply_apply] at hl
  exact hl.trans (graphLift_dist_le (markedHeight h i) hL _ _)

/-- At the certified slope bound, the projected clearance exceeds the
R42 lateral comparison radius. Thus a horizontal displacement within
that radius keeps the projection strictly inside the marked facet. -/
theorem r42_projected_perturbation (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hL : ∀ x y, |markedHeight h i x - markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y)
    (hq : q ∈ facetCatalog h i) {x y : Ambient 2} (hx : x ∈ closedSquare (facetAnchor h i) q)
    (hoff : dist ((flatten (markedHeight h i)).symm x) y ≤ (8+(Certificate.b:ℝ))*octadicScale q.level) :
    y ∈ interior (markedCell i) := by
  by_contra hy
  let L := (Certificate.slope:ℝ)
  let D := 8+(Certificate.b:ℝ)
  have hD : 0 ≤ D := by norm_num [D, Certificate.b]
  have hL0 : (0:ℝ) ≤ 1+L^2 := by positivity
  have geo : D^2*(1+L^2) < 300 := by
    change (8+(Certificate.b:ℝ))^2*(1+(Certificate.slope:ℝ)^2) < 300
    exact_mod_cast Certificate.mixed_geometry.2.2.1
  have hbound : Real.sqrt (1+L^2)*D < 10*Real.sqrt 3 := by
    apply (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hD) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hL0,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith only [geo]
  have hb := mul_lt_mul_of_pos_right hbound (octadicScale_pos q.level)
  rw [mul_assoc] at hb
  have hclear := facetCatalog_projected_clearance h i hL hq hx hy
  have hr := mul_le_mul_of_nonneg_left hoff (Real.sqrt_nonneg (1+L^2))
  exact (not_lt_of_ge (hclear.trans hr)) hb

private theorem dropLast_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem dist_planeEmbed_dropLast (z : Ambient 3) :
    dist z (planeEmbed (dropLast z)) = |z.ofLp 2| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  have he : planeEmbed (dropLast z) = graphLift (0 : Ambient 2 →ᵃ[ℝ] ℝ) (dropLast z) := rfl
  have h₀ : (dropLast z).ofLp 0 = z.ofLp 0 := rfl
  have h₁ : (dropLast z).ofLp 1 = z.ofLp 1 := rfl
  rw [he,PiLp.dist_sq_eq_of_L2,Fin.sum_univ_three,graphLift_0,graphLift_1,graphLift_2,h₀,h₁]
  simp

/-- For a 3D isometry aligned with the intrinsic facet chart, the complete
child pyramid projects to the open marked facet. The alignment and the
physical affine slope bound are the local hypotheses. -/
theorem orientedWindow_projects_inside (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ facetCatalog h i)
    (hL : ∀ x y, |markedHeight h i x - markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y)
    (F : Ambient 3 → Ambient 3) (hF : Isometry F)
    (aligned : ∀ u, F (planeEmbed u) = graphLift (markedHeight h i) ((flatten (markedHeight h i)).symm u))
    {z : Ambient 3} (hz : z ∈ (intrinsicPlacement (facetAnchor h i) q).chart '' SixFaces.horizontalPyramid) :
    dropLast (F z) ∈ interior (markedCell i) := by
  have hu := intrinsicWindow_projection hz
  apply r42_projected_perturbation h i hL hq (openSquare_subset_closedSquare _ _ hu)
  have hd := dropLast_dist_le (F (planeEmbed (dropLast z))) (F z)
  rw [hF.dist_eq,dist_comm (planeEmbed (dropLast z)),dist_planeEmbed_dropLast,aligned,dropLast_graphLift] at hd
  have hl := intrinsicWindow_height hz
  have hr : (1/10:ℝ) ≤ 8+(Certificate.b:ℝ) := by norm_num [Certificate.b]
  have hh : octadicScale q.level/10 ≤ (8+(Certificate.b:ℝ))*octadicScale q.level := by
    rw [div_eq_mul_inv,mul_comm (octadicScale q.level)]
    rw [one_div] at hr
    exact mul_le_mul_of_nonneg_right hr (octadicScale_pos _).le
  exact hd.trans (hl.trans hh)

end ActualFacets

end ABG4.OctadicWhitney
