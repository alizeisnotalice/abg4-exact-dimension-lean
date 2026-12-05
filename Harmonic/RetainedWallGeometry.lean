module

public import Harmonic.EuclideanWiener
public import Harmonic.AffineWallTube
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Retained wall geometry for the double pyramid

Adapted from ABG5's `RootWallCover.lean` (SHA-256 `d17778b22dc783f97ccc8c8fb06a8f211b5b1eb424219bac833872740fd8a529`),
`CubeLists.lean` (SHA-256 `0f02c55d5ef89a3d1cbba0dfc8c829d8e02541a3d358be3b7e67b775715fd9ae`), and
the grid cell formula in `Grid.lean` (SHA-256 `b06947adc7d1771bb056968d0980d549fd83dc4ec5d3434d9aae409992831faf`).
The rescaling lemmas come from the subsequent source excerpt (SHA-256
`fbcb6b3e316864a4e839debcab236e3fffed5194dae286254c6b961f76289521`).
-/

@[expose] public section

namespace Harmonic

noncomputable section

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ}

/-- Distance from the base coordinate to the nearer of its two cube walls.
The cube has center `o` and side length `ell`. -/
def pyramidWallGap (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (x : Ambient (n+1)) : ℝ :=
  ell / 2 - |x i.castSucc - o i.castSucc|

/-- Normal height relative to the flat base of a cube. -/
def pyramidHeight (o x : Ambient (n+1)) : ℝ := |x (Fin.last n) - o (Fin.last n)|

/-- The literal open double pyramid over the cube. For a nonempty set of
base coordinates these strict facet inequalities also put the base point in
the open cube. The unit cube has `ell = 1`. -/
def rootDoublePyramid (o : Ambient (n+1)) (ell b : ℝ) : Set (Ambient (n+1)) :=
  {x | ∀ i : Fin n, pyramidHeight o x < b * pyramidWallGap o ell i x}

/-- The closed thinner pyramid, including all its base-edge points. -/
def closedThinPyramid (o : Ambient (n+1)) (ell b' : ℝ) : Set (Ambient (n+1)) :=
  {x | ∀ i : Fin n, 0 ≤ pyramidWallGap o ell i x ∧
    pyramidHeight o x ≤ b' * pyramidWallGap o ell i x}

/-- The physical root is the frontier in the open double pyramid. -/
def doublePyramidRoot (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b : ℝ) :
    Set (Ambient (n+1)) := frontier D ∩ rootDoublePyramid o ell b

/-- The thin part of the frontier with at least `δ` base clearance. -/
def retainedWallPatch (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b' δ : ℝ) :
    Set (Ambient (n+1)) :=
  frontier D ∩ closedThinPyramid o ell b' ∩ {x | ∀ i : Fin n, δ ≤ pyramidWallGap o ell i x}

private theorem continuous_wallGap (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) :
    Continuous (pyramidWallGap o ell i) :=
  continuous_const.sub (((PiLp.continuous_apply 2 _ i.castSucc).sub continuous_const).abs)

private theorem continuous_pyramidHeight (o : Ambient (n+1)) : Continuous (pyramidHeight o) :=
  ((PiLp.continuous_apply 2 _ (Fin.last n)).sub continuous_const).abs

theorem isOpen_rootDoublePyramid (o : Ambient (n+1)) (ell b : ℝ) :
    IsOpen (rootDoublePyramid o ell b) := by
  rw [show rootDoublePyramid o ell b = ⋂ i : Fin n,
    {x | pyramidHeight o x < b * pyramidWallGap o ell i x} by ext x; simp [rootDoublePyramid]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_pyramidHeight o)
    (continuous_const.mul (continuous_wallGap o ell i))

theorem isClosed_closedThinPyramid (o : Ambient (n+1)) (ell b' : ℝ) :
    IsClosed (closedThinPyramid o ell b') := by
  rw [show closedThinPyramid o ell b' = ⋂ i : Fin n,
    {x | 0 ≤ pyramidWallGap o ell i x} ∩ {x | pyramidHeight o x ≤ b' * pyramidWallGap o ell i x} by
      ext x; simp [closedThinPyramid]]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_wallGap o ell i)).inter
    (isClosed_le (continuous_pyramidHeight o) (continuous_const.mul (continuous_wallGap o ell i)))

theorem measurableSet_doublePyramidRoot (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    (ell b : ℝ) : MeasurableSet (doublePyramidRoot D o ell b) :=
  isClosed_frontier.measurableSet.inter (isOpen_rootDoublePyramid o ell b).measurableSet

/-- Local agreement of the actual domains inside the open pyramid gives the
same physical root aperture for both frontiers. -/
theorem doublePyramidRoot_eq_of_agree {D U : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b : ℝ} (h : D ∩ rootDoublePyramid o ell b = U ∩ rootDoublePyramid o ell b) :
    doublePyramidRoot D o ell b = doublePyramidRoot U o ell b := by
  have ho := isOpen_rootDoublePyramid o ell b
  calc
    frontier D ∩ rootDoublePyramid o ell b =
        frontier (D ∩ rootDoublePyramid o ell b) ∩ rootDoublePyramid o ell b :=
      (frontier_inter_open_inter ho).symm
    _ = frontier U ∩ rootDoublePyramid o ell b := by rw [h, frontier_inter_open_inter ho]

/-- A point in the thin aperture with base clearance `δ` has an explicit
ambient ball inside the full pyramid. The factor uses the facet slope and
is uniform in the side length, the center and the dimension. -/
theorem ball_subset_rootDoublePyramid_of_clearance {o x : Ambient (n+1)} {ell b b' δ : ℝ}
    (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, δ ≤ pyramidWallGap o ell i x) :
    ball x ((b-b')/(1+b)*δ) ⊆ rootDoublePyramid o ell b := by
  have hb : 0 < b := hb'.trans_lt hbb
  have h1b : 0 < 1+b := by positivity
  intro y hy i
  have hd : (1+b) * dist y x < (b-b') * δ := by
    have he : (1+b) * ((b-b')/(1+b)*δ) = (b-b') * δ := by
      rw [← mul_assoc, mul_div_cancel₀ _ h1b.ne']
    exact (mul_lt_mul_of_pos_left hy h1b).trans_eq he
  have hdist (j : Fin (n+1)) : |y j - x j| ≤ dist y x := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le y x j
  have hg : pyramidWallGap o ell i x - dist y x ≤ pyramidWallGap o ell i y := by
    have hh := abs_sub_abs_le_abs_sub (y i.castSucc - o i.castSucc) (x i.castSucc - o i.castSucc)
    have he : (y i.castSucc - o i.castSucc) - (x i.castSucc - o i.castSucc) =
        y i.castSucc - x i.castSucc := by ring
    rw [he] at hh
    dsimp [pyramidWallGap]
    linarith [hh, hdist i.castSucc]
  have ht : pyramidHeight o y ≤ pyramidHeight o x + dist y x := by
    have hh := abs_sub_abs_le_abs_sub (y (Fin.last n) - o (Fin.last n)) (x (Fin.last n) - o (Fin.last n))
    have he : (y (Fin.last n) - o (Fin.last n)) - (x (Fin.last n) - o (Fin.last n)) =
        y (Fin.last n) - x (Fin.last n) := by ring
    rw [he] at hh
    dsimp [pyramidHeight]
    linarith [hh, hdist (Fin.last n)]
  have hgap' := mul_le_mul_of_nonneg_left (hgap i) (sub_nonneg.mpr hbb.le)
  have hg' := mul_le_mul_of_nonneg_left hg hb.le
  exact lt_of_le_of_lt ht (by linarith only [hd, hgap', hg', (hthin i).2])

/-- Every retained point is in the open root and satisfies the advertised wall
clearance. Conversely, for a thinner root, all such root points are retained. -/
theorem retainedWallPatch_eq_of_thin {D : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b b' δ : ℝ} (hb' : 0 ≤ b') (hbb : b' < b) (hδ : 0 < δ)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b') :
    retainedWallPatch D o ell b' δ = doublePyramidRoot D o ell b ∩
      {x | ∀ i, δ ≤ pyramidWallGap o ell i x} := by
  have hr : 0 < (b-b')/(1+b)*δ := by positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  ext x
  constructor
  · rintro ⟨⟨hD, ht⟩, hgap⟩
    exact ⟨⟨hD, ball_subset_rootDoublePyramid_of_clearance hb' hbb ht hgap (mem_ball_self hr)⟩, hgap⟩
  · rintro ⟨hx, hg⟩
    exact ⟨⟨hx.1, hthin hx⟩, hg⟩

private theorem ambient_norm_lt_of_coordinate_bound {d : ℕ} {t : ℝ} (ht : 0 < t) {x : Ambient d}
    (h : ∀ i, |x i| ≤ t) : ‖x‖ < (d+1 : ℝ)*t := by
  have hSq : ‖x‖^2 ≤ (d : ℝ)*t^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, t^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = _ := by simp
  have hStrict : (d : ℝ)*t^2 < ((d+1 : ℝ)*t)^2 := by
    have hd : (d : ℝ) < (d+1 : ℝ)^2 := by nlinarith [sq_nonneg (d : ℝ)]
    simpa only [mul_pow] using (mul_lt_mul_of_pos_right hd (sq_pos_of_pos ht))
  nlinarith [norm_nonneg x, mul_pos (show 0 < (d+1 : ℝ) by positivity) ht]

/-- An explicit enclosing ball for the thinner cube aperture. -/
theorem closedThinPyramid_subset_ball (hn : 0 < n) {o : Ambient (n+1)} {ell b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') :
    closedThinPyramid o ell b' ⊆ ball o ((n+2 : ℝ) * ((1+b')*ell)) := by
  intro x hx
  change dist x o < _
  rw [dist_eq_norm]
  have hell' : 0 < (1+b')*ell := by positivity
  have hcoord (j : Fin (n+1)) : |(x-o) j| ≤ (1+b')*ell := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have he := (hx ⟨0, hn⟩).2
      have hg : pyramidWallGap o ell ⟨0, hn⟩ x ≤ ell/2 := sub_le_self _ (abs_nonneg _)
      have ht := he.trans (mul_le_mul_of_nonneg_left hg hb')
      have hmul := mul_nonneg hb' hell.le
      simp only [pyramidHeight, PiLp.sub_apply] at ht ⊢
      nlinarith
    · have hg := (hx i).1
      simp only [pyramidWallGap, PiLp.sub_apply] at hg ⊢
      nlinarith [mul_nonneg hb' hell.le]
  have hcast : ((n+1 : ℕ) : ℝ)+1 = (n : ℝ)+2 := by push_cast; ring
  have hnorm := ambient_norm_lt_of_coordinate_bound hell' hcoord
  rw [hcast] at hnorm
  exact hnorm

/-- The retained set is compact even though the root aperture is open. -/
theorem isCompact_retainedWallPatch (hn : 0 < n) (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    {ell b' : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b') (δ : ℝ) :
    IsCompact (retainedWallPatch D o ell b' δ) := by
  have hclear : IsClosed {x | ∀ i, δ ≤ pyramidWallGap o ell i x} := by
    rw [show {x | ∀ i, δ ≤ pyramidWallGap o ell i x} = ⋂ i, {x | δ ≤ pyramidWallGap o ell i x} by
      ext x; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_wallGap o ell i)
  exact (isCompact_closedBall o ((n+2 : ℝ)*((1+b')*ell))).of_isClosed_subset
    ((isClosed_frontier.inter (isClosed_closedThinPyramid o ell b')).inter hclear)
    (fun _ hx => mem_closedBall.mpr (closedThinPyramid_subset_ball hn hell hb' hx.1.2).le)

/-- Translation and dilation from the unit cube to the physical cube. -/
def pyramidRescale (o : Ambient (n+1)) (ell : ℝ) (x : Ambient (n+1)) : Ambient (n+1) := o + ell • x

theorem pyramidWallGap_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 ≤ ell) (i : Fin n) :
    pyramidWallGap o ell i (pyramidRescale o ell x) = ell * pyramidWallGap 0 1 i x := by
  have he : pyramidRescale o ell x i.castSucc - o i.castSucc = ell * x i.castSucc := by
    simp [pyramidRescale, PiLp.add_apply, PiLp.smul_apply]
  simp only [pyramidWallGap, he, abs_mul, abs_of_nonneg hell, PiLp.zero_apply, sub_zero]
  ring

theorem pyramidHeight_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 ≤ ell) :
    pyramidHeight o (pyramidRescale o ell x) = ell * pyramidHeight 0 x := by
  have he : pyramidRescale o ell x (Fin.last n) - o (Fin.last n) = ell * x (Fin.last n) := by
    simp [pyramidRescale, PiLp.add_apply, PiLp.smul_apply]
  simp only [pyramidHeight, he, abs_mul, abs_of_nonneg hell, PiLp.zero_apply, sub_zero]

/-- Normalizing a physical cube preserves the literal double-pyramid test. -/
theorem mem_rootDoublePyramid_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 < ell) (b : ℝ) :
    pyramidRescale o ell x ∈ rootDoublePyramid o ell b ↔ x ∈ rootDoublePyramid 0 1 b := by
  change (∀ i, pyramidHeight o (pyramidRescale o ell x) < b*pyramidWallGap o ell i (pyramidRescale o ell x)) ↔ _
  simp only [pyramidHeight_rescale o x hell.le, pyramidWallGap_rescale o x hell.le, mul_left_comm b ell,
    rootDoublePyramid, mem_ofPred_eq]
  exact ⟨fun h i => lt_of_mul_lt_mul_left (h i) hell.le,
    fun h i => mul_lt_mul_of_pos_left (h i) hell⟩

/-- At relative wall clearance `δ`, the physical complement is at least
`ell · δ · (b-b′)/(1+b)` from the point. This is the per-cell margin used
by the address ball trap. -/
theorem relative_distance_le_of_outside_rootDoublePyramid
    {o x y : Ambient (n+1)} {ell b b' δ : ℝ}
    (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, ell*δ ≤ pyramidWallGap o ell i x)
    (hy : y ∉ rootDoublePyramid o ell b) : ((b-b')/(1+b))*(ell*δ) ≤ dist y x := by
  apply le_of_not_gt
  exact fun h => hy (ball_subset_rootDoublePyramid_of_clearance hb' hbb hthin hgap h)

/-- Under a similarity chart, the distance from a retained unit-pyramid point
to the complement of the physical chart aperture has the chart scale factor. -/
theorem scaled_distance_le_of_outside_chart_rootDoublePyramid
    (chart : Ambient (n+1) ≃ₜ Ambient (n+1)) {s : ℝ} (hs : 0 ≤ s)
    (hdist : ∀ u v, dist (chart u) (chart v) = s * dist u v)
    {x y : Ambient (n+1)} {b b' δ : ℝ} (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : x ∈ closedThinPyramid 0 1 b') (hgap : ∀ i, δ ≤ pyramidWallGap 0 1 i x)
    (hy : y ∉ chart '' rootDoublePyramid 0 1 b) :
    s * (((b-b')/(1+b))*δ) ≤ dist y (chart x) := by
  have hout : chart.symm y ∉ rootDoublePyramid 0 1 b := fun h =>
    hy ⟨chart.symm y, h, chart.apply_symm_apply y⟩
  have hclear := relative_distance_le_of_outside_rootDoublePyramid hb' hbb hthin
    (fun i => by simpa only [one_mul] using hgap i) hout
  have hscale := hdist (chart.symm y) x
  rw [chart.apply_symm_apply] at hscale
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hclear) hs

section WallEdges

/-- The linear direction of the affine edge where one base wall meets the
plane of the cube. -/
def pyramidWallDirection (i : Fin n) : Submodule ℝ (Ambient (n+1)) :=
  (EuclideanSpace.proj i.castSucc).ker ⊓ (EuclideanSpace.proj (Fin.last n)).ker

/-- A point on either affine wall edge, with the other coordinates copied
from the center. -/
def pyramidWallOrigin (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) : Ambient (n+1) :=
  o + EuclideanSpace.single i.castSucc (if upper then ell/2 else -(ell/2))

/-- The affine extension of the edge in the base plane. -/
def pyramidWallEdge (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) : Set (Ambient (n+1)) :=
  {y | y-pyramidWallOrigin o ell i upper ∈ pyramidWallDirection i}

private theorem base_coord_ne_last (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at he
  exact (Nat.ne_of_lt i.isLt) he

/-- The two perpendicular coordinate directions give the required
codimension of every affine wall edge. -/
theorem pyramidWallDirection_codim (i : Fin n) :
    2 ≤ Module.finrank ℝ (pyramidWallDirection i)ᗮ := by
  let I : Fin 2 → Fin (n+1) := ![i.castSucc, Fin.last n]
  have hI : Function.Injective I := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [I, base_coord_ne_last i, (base_coord_ne_last i).symm]
  let K := pyramidWallDirection i
  have hv (j : Fin 2) : EuclideanSpace.single (I j) (1 : ℝ) ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro x hx
    have hx' : x i.castSucc = 0 ∧ x (Fin.last n) = 0 := hx
    fin_cases j <;> simp [I, EuclideanSpace.inner_single_right, hx'.1, hx'.2]
  let v (j : Fin 2) : Kᗮ := ⟨EuclideanSpace.single (I j) (1 : ℝ), hv j⟩
  have hE : LinearIndependent ℝ (fun j : Fin (n+1) => EuclideanSpace.single j (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single.linearIndependent
  have hvE : LinearIndependent ℝ ((Kᗮ).subtype ∘ v) := hE.comp I hI
  have hvK := LinearIndependent.of_comp (Kᗮ).subtype hvE
  simpa only [Fintype.card_fin] using hvK.fintype_card_le_finrank

/-- The affine edge is exactly the intersection of a literal vertical wall
plane with the flat base plane. -/
theorem mem_pyramidWallEdge_iff (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool)
    (y : Ambient (n+1)) : y ∈ pyramidWallEdge o ell i upper ↔
    y i.castSucc = o i.castSucc + (if upper then ell/2 else -(ell/2)) ∧
    y (Fin.last n) = o (Fin.last n) := by
  change ((y-pyramidWallOrigin o ell i upper) i.castSucc = 0 ∧
    (y-pyramidWallOrigin o ell i upper) (Fin.last n) = 0) ↔ _
  simp [pyramidWallOrigin, PiLp.sub_apply, PiLp.add_apply, EuclideanSpace.single,
    (base_coord_ne_last i).symm, sub_eq_zero]

private theorem infDist_pyramidWallEdge_le (o x : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) :
    infDist x (pyramidWallEdge o ell i upper) ≤
      |x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))| + pyramidHeight o x := by
  let a := x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))
  let t := x (Fin.last n) - o (Fin.last n)
  let y := x - (EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last n) t)
  have hy : y ∈ pyramidWallEdge o ell i upper := by
    rw [mem_pyramidWallEdge_iff]
    constructor <;> simp [y, a, t, PiLp.sub_apply, PiLp.add_apply, EuclideanSpace.single,
      base_coord_ne_last i, (base_coord_ne_last i).symm]
  calc
    infDist x (pyramidWallEdge o ell i upper) ≤ dist x y := infDist_le_dist_of_mem hy
    _ = ‖EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last n) t‖ := by
      rw [dist_eq_norm, show x-y = EuclideanSpace.single i.castSucc a +
        EuclideanSpace.single (Fin.last n) t by simp [y]]
    _ ≤ _ := by
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, a, t, pyramidHeight] using
        norm_add_le (EuclideanSpace.single i.castSucc a) (EuclideanSpace.single (Fin.last n) t)

/-- A base strip of width `δ` in the thin aperture is inside one of the
literal affine wall-edge tubes, with width multiplied by `1+b'`. -/
theorem thin_pyramid_wall_tube {o x : Ambient (n+1)} {ell b' δ : ℝ}
    (hb' : 0 ≤ b') (hthin : x ∈ closedThinPyramid o ell b') (i : Fin n)
    (hgap : pyramidWallGap o ell i x < δ) :
    ∃ upper : Bool, x ∈ entryTube (pyramidWallEdge o ell i upper) ((1+b')*δ) := by
  let v := x i.castSucc - o i.castSucc
  let upper := decide (0 ≤ v)
  have hwall : |x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))| =
      pyramidWallGap o ell i x := by
    by_cases hv : 0 ≤ v
    · have he : x i.castSucc - (o i.castSucc + ell/2) = v - ell/2 := by dsimp [v]; ring
      have hbase : v ≤ ell/2 := by
        have hh := (hthin i).1
        change 0 ≤ ell/2 - |v| at hh
        rwa [abs_of_nonneg hv, sub_nonneg] at hh
      simp only [upper, decide_eq_true hv, ite_true, he, abs_of_nonpos (sub_nonpos.mpr hbase)]
      change -(v-ell/2) = ell/2 - |v|
      rw [abs_of_nonneg hv]
      ring
    · have hv' : v ≤ 0 := (lt_of_not_ge hv).le
      have he : x i.castSucc - (o i.castSucc + -(ell/2)) = v + ell/2 := by dsimp [v]; ring
      have hbase : 0 ≤ v + ell/2 := by
        have hh := (hthin i).1
        change 0 ≤ ell/2 - |v| at hh
        rw [abs_of_nonpos hv'] at hh
        linarith
      simp only [upper, decide_eq_false hv, Bool.false_eq_true, ite_false, he, abs_of_nonneg hbase]
      change v + ell/2 = ell/2 - |v|
      rw [abs_of_nonpos hv']
      ring
  refine ⟨upper, ?_⟩
  change infDist x (pyramidWallEdge o ell i upper) < (1+b')*δ
  have hdist := infDist_pyramidWallEdge_le o x ell i upper
  rw [hwall] at hdist
  have hh := (hthin i).2
  have hlt := mul_lt_mul_of_pos_left hgap (show 0 < 1+b' by positivity)
  linarith only [hdist, hh, hlt]

end WallEdges
section CountedCover

private def gridCell {d : ℕ} (s : ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i => ⌊x i / s⌋

private theorem floor_distance {s x y : ℝ} (hs : 0 < s)
    (h : ⌊x/s⌋ = ⌊y/s⌋) : dist x y < s := by
  have hx := Int.floor_le (x/s)
  have hy := Int.floor_le (y/s)
  have hx' := Int.lt_floor_add_one (x/s)
  have hy' := Int.lt_floor_add_one (y/s)
  rw [h] at hx hx'
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh : y/s-x/s < 1 := by linarith
    rw [← sub_div,div_lt_one hs] at hh
    linarith
  · have hh : x/s-y/s < 1 := by linarith
    rwa [← sub_div,div_lt_one hs] at hh

/-- Equality of half-open Euclidean cube codes bounds the diameter in
the Euclidean norm, including when points lie on grid faces. -/
private theorem grid_cell_diameter {n : ℕ} {s : ℝ} (hs : 0 < s) (x y : Ambient n)
    (h : gridCell s x.ofLp = gridCell s y.ofLp) : dist x y < (n+1 : ℝ)*s := by
  have hi (i : Fin n) : dist (x i) (y i) < s := floor_distance hs (congrFun h i)
  have hsq : dist x y ^ 2 ≤ (n:ℝ)*s^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin n, s^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hi i).le _
      _ = _ := by simp
  have hg : (n : ℝ)*s^2 < ((n+1 : ℝ)*s)^2 := by
    have hfac : (n : ℝ) < (n+1 : ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    simpa [mul_pow] using mul_lt_mul_of_pos_right hfac (sq_pos_of_pos hs)
  nlinarith [dist_nonneg (x:=x) (y:=y), mul_pos (show 0 < (n+1:ℝ) by positivity) hs]


/-- A bounded Euclidean patch has a finite cover by balls centered in the
patch, with a uniform polynomial bound on their number. The centers are
chosen one per occupied half-open Euclidean grid cell. -/
theorem exists_counted_ball_cover {d : ℕ} {o : Ambient d} {K : Set (Ambient d)} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hK : K ⊆ closedBall o R) :
    ∃ T : Finset (Ambient d), (∀ y ∈ T, y ∈ K) ∧ K ⊆ ⋃ y ∈ T, ball y r ∧
      (T.card : ℝ) ≤ (2*R/(r/(d+1 : ℝ))+2)^d := by
  classical
  let s := r/(d+1 : ℝ)
  have hs : 0 < s := div_pos hr (by positivity)
  let a : ℤ := ⌊-R/s⌋
  let b : ℤ := ⌊R/s⌋
  let J := Finset.Icc a b
  let F := Fintype.piFinset (fun _ : Fin d => J)
  let code (x : Ambient d) : Fin d → ℤ := gridCell s (x-o).ofLp
  let Occ := F.filter (fun z => ∃ x ∈ K, code x = z)
  let center (z : Occ) : Ambient d := (Finset.mem_filter.mp z.property).2.choose
  let T := Occ.attach.image center
  have hcenter (z : Occ) : center z ∈ K ∧ code (center z) = z.val :=
    (Finset.mem_filter.mp z.property).2.choose_spec
  have hF {x : Ambient d} (hx : x ∈ K) : code x ∈ F := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hn : ‖x-o‖ ≤ R := by rw [← dist_eq_norm]; exact hK hx
    have hb : |(x-o) i| ≤ R :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-o) i : |(x-o) i| ≤ ‖x-o‖).trans hn
    have h2 := abs_le.mp hb
    exact Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h2.1 hs.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h2.2 hs.le)⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hcenter z).1
  · intro x hx
    let z : Occ := ⟨code x, Finset.mem_filter.mpr ⟨hF hx, x, hx, rfl⟩⟩
    have hdist := grid_cell_diameter hs (x-o) (center z-o) (hcenter z).2.symm
    rw [dist_sub_right] at hdist
    have hScale : (d+1 : ℝ)*s = r := by dsimp [s]; rw [mul_div_cancel₀ _ (by positivity)]
    rw [hScale] at hdist
    exact mem_iUnion₂.mpr ⟨center z, Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩, hdist⟩
  · have hcard : (J.card : ℝ) ≤ 2*R/s+2 := by
      have hab : a ≤ b := Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hs.le)
      have hn : 0 ≤ b+1-a := by omega
      have hcast : (J.card : ℝ) = (b : ℝ)+1-(a : ℝ) := by
        change ((Finset.Icc a b).card : ℝ) = _
        rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_sub, Int.cast_add, Int.cast_one]
      rw [hcast]
      have hapos : -R/s < (a : ℝ)+1 := Int.lt_floor_add_one _
      have hbneg : (b : ℝ) ≤ R/s := Int.floor_le _
      have hmul : 2*R/s = R/s-(-R/s) := by ring
      linarith only [hapos, hbneg, hmul]
    have hattach : Occ.attach.card ≤ F.card := by
      rw [Finset.card_attach]
      exact Finset.card_filter_le _ _
    have hTF : T.card ≤ F.card := Finset.card_image_le.trans hattach
    calc
      _ ≤ (F.card : ℝ) := by exact_mod_cast hTF
      _ = (J.card : ℝ)^d := by simp [F]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _

/-- Radius of each local window. Its fixed `Λ`-enlargement fits in the
literal open pyramid for all centers of wall clearance at least `δ`. -/
def rootWallWindowRadius (b b' Λ δ : ℝ) : ℝ := ((b-b')/(1+b))*δ/(Λ+1)

/-- A counted cover of the actual retained frontier by the inner balls of
local return windows. Their fixed enlargements lie in the common open patch. -/
theorem exists_counted_retained_wall_cover (hn : 0 < n) (D : Set (Ambient (n+1)))
    (o : Ambient (n+1)) {ell b b' Λ δ : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b')
    (hbb : b' < b) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    let K := retainedWallPatch D o ell b' δ
    let r := rootWallWindowRadius b b' Λ δ
    let R := (n+2 : ℝ)*((1+b')*ell)
    ∃ T : Finset (Ambient (n+1)), (∀ y ∈ T, y ∈ K) ∧ K ⊆ ⋃ y ∈ T, ball y (r/2) ∧
      (∀ y ∈ T, ball y (Λ*r) ⊆ rootDoublePyramid o ell b) ∧
      (T.card : ℝ) ≤ (2*R/((r/2)/((n+1 : ℕ)+1 : ℝ))+2)^(n+1) := by
  intro K r R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r, rootWallWindowRadius]; positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  have hK : K ⊆ closedBall o R := fun _ hx =>
    mem_closedBall.mpr (closedThinPyramid_subset_ball hn hell hb' hx.1.2).le
  obtain ⟨T, hT, hcov, hc⟩ := exists_counted_ball_cover hR.le (half_pos hr) hK
  refine ⟨T, hT, hcov, ?_, hc⟩
  intro y hy
  refine (ball_subset_ball ?_).trans
    (ball_subset_rootDoublePyramid_of_clearance hb' hbb (hT y hy).1.2 (hT y hy).2)
  have hq : 0 < ((b-b')/(1+b))*δ := by positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  dsimp [r, rootWallWindowRadius]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < Λ+1)]
  nlinarith

end CountedCover
section WallMass

/-- Points whose base coordinate is within `δ` of one of the cube walls. -/
def pyramidWallStrip (o : Ambient (n+1)) (ell δ : ℝ) : Set (Ambient (n+1)) :=
  {x | ∃ i, pyramidWallGap o ell i x < δ}

/-- Outside-root points are included in the bad set, since they have zero
mass in the normalized root law. -/
def doublePyramidBadWall (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b δ : ℝ) :
    Set (Ambient (n+1)) := (doublePyramidRoot D o ell b)ᶜ ∪ pyramidWallStrip o ell δ

theorem measurableSet_pyramidWallStrip (o : Ambient (n+1)) (ell δ : ℝ) :
    MeasurableSet (pyramidWallStrip o ell δ) := by
  rw [show pyramidWallStrip o ell δ = ⋃ i, {x | pyramidWallGap o ell i x < δ} by
    ext x; simp [pyramidWallStrip]]
  exact MeasurableSet.iUnion fun i => measurableSet_lt (continuous_wallGap o ell i).measurable measurable_const

theorem measurableSet_doublePyramidBadWall (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    (ell b δ : ℝ) : MeasurableSet (doublePyramidBadWall D o ell b δ) :=
  (measurableSet_doublePyramidRoot D o ell b).compl.union (measurableSet_pyramidWallStrip o ell δ)

theorem compl_badWall_eq_retainedWallPatch {D : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b b' δ : ℝ} (hb' : 0 ≤ b') (hbb : b' < b) (hδ : 0 < δ)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b') :
    (doublePyramidBadWall D o ell b δ)ᶜ = retainedWallPatch D o ell b' δ := by
  rw [retainedWallPatch_eq_of_thin hb' hbb hδ hthin]
  ext x
  simp [doublePyramidBadWall, pyramidWallStrip]

/-- A central frontier ball gives a lower bound on the root mass, and the
literal thin aperture gives an enclosing-ball upper bound. -/
theorem doublePyramidRoot_mass_bracket {D : Set (Ambient (n+1))} {μ : Measure (Ambient (n+1))}
    (hn : 0 < n) (hsupp : μ (frontier D)ᶜ = 0) {o x : Ambient (n+1)} {ell b b' δ : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b')
    (hx : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, δ ≤ pyramidWallGap o ell i x) :
    μ (ball x ((b-b')/(1+b)*δ)) ≤ μ (doublePyramidRoot D o ell b) ∧
      μ (doublePyramidRoot D o ell b) ≤ μ (ball o ((n+2 : ℝ)*((1+b')*ell))) := by
  let U := ball x ((b-b')/(1+b)*δ)
  have hae : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr hsupp
  have he : U =ᵐ[μ] U ∩ frontier D := hae.mono fun y hy => ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
  refine ⟨?_, measure_mono (hthin.trans (closedThinPyramid_subset_ball hn hell hb'))⟩
  calc
    μ U = μ (U ∩ frontier D) := measure_congr he
    _ ≤ μ (doublePyramidRoot D o ell b) := measure_mono fun y hy =>
      ⟨hy.2, ball_subset_rootDoublePyramid_of_clearance hb' hbb hx hgap hy.1⟩

end WallMass

end
end Harmonic
