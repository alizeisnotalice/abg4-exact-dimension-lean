module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Quantitative finite covering of bounded line sections and their neighborhoods. -/

@[expose] public section
namespace ABG4.FiniteLineTubeCover

open Finset MeasureTheory Metric Set

/-- The open radius-`r` neighborhood, empty when the set of centers is empty. -/
def tube {E : Type*} [MetricSpace E] (A : Set E) (r : ℝ) : Set E := ⋃ y ∈ A, ball y r

theorem mem_tube {E : Type*} [MetricSpace E] {A : Set E} {r : ℝ} {x : E} :
    x ∈ tube A r ↔ ∃ y ∈ A, dist x y < r := by simp [tube]

theorem isOpen_tube {E : Type*} [MetricSpace E] (A : Set E) (r : ℝ) : IsOpen (tube A r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- A line section in a ball of radius `R` has an open radius-`r` cover with at most
`4R/r+1` centers. One point of the section fixes the origin of the parameter interval. -/
theorem exists_cover_bounded_line {E : Type*} [MetricSpace E] (f : ℝ → E) (hf : Isometry f)
    (z : E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ centers : Finset E, (centers.card : ℝ) ≤ 4 * R / r + 1 ∧
      range f ∩ closedBall z R ⊆ ⋃ c ∈ centers, ball c r := by
  classical
  by_cases h : (range f ∩ closedBall z R).Nonempty
  · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h
    let start := u - 2 * R
    let K := ⌊4 * R / r⌋₊ + 1
    let centers := (Finset.range K).image fun j : ℕ => f (start + j * r)
    refine ⟨centers, ?_, ?_⟩
    · have hcard : centers.card ≤ K := Finset.card_image_le.trans_eq (Finset.card_range K)
      have hcardR : (centers.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
      exact hcardR.trans (by
        dsimp [K]
        push_cast
        exact add_le_add_left (Nat.floor_le (by positivity)) 1)
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      have hd : dist v u ≤ 2 * R := by
        rw [← hf.dist_eq]
        have h₁ := mem_closedBall.mp hv
        have h₂ := mem_closedBall.mp hu
        rw [dist_comm] at h₂
        linarith only [h₁, h₂, dist_triangle (f v) z (f u)]
      rw [Real.dist_eq, abs_le] at hd
      have hlow : 0 ≤ (v - start) / r := div_nonneg (by dsimp [start]; linarith only [hd.1]) hr.le
      have hhigh : (v - start) / r ≤ 4 * R / r := by
        apply div_le_div_of_nonneg_right _ hr.le
        dsimp [start]
        linarith only [hd.2]
      let j := ⌊(v-start) / r⌋₊
      have hj : j < K := Nat.lt_succ_of_le (Nat.floor_le_floor hhigh)
      apply mem_iUnion₂.mpr
      refine ⟨f (start+j*r), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, ?_⟩
      apply mem_ball.mpr
      rw [hf.dist_eq, Real.dist_eq]
      have h₁ := (le_div_iff₀ hr).mp (Nat.floor_le hlow)
      have h₂ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((v-start)/r))
      change (j : ℝ) * r ≤ v - start at h₁
      change v - start < ((j : ℝ) + 1) * r at h₂
      rw [abs_of_nonneg (by linarith only [h₁])]
      linarith only [h₂]
  · refine ⟨∅, by simp; positivity, ?_⟩
    intro x hx
    exact (h ⟨x,hx⟩).elim

/-- Translate a line in a unit direction to parametrize it isometrically by arclength. -/
theorem isometry_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (hv : ‖v‖ = 1) : Isometry (fun t : ℝ => a + t • v) := by
  apply Isometry.of_dist_eq
  intro u w
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
    Real.dist_eq]

/-- Every affine line in a nonzero direction has an isometric parametrization. -/
theorem exists_isometry_range_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (hv : v ≠ 0) :
    ∃ f : ℝ → E, Isometry f ∧ range f = range (fun t : ℝ => a + t • v) := by
  have hpos := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  refine ⟨fun t => a + t • u, isometry_affine_line a u hu, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * ‖v‖⁻¹, by simp only [u, smul_smul]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t * ‖v‖, ?_⟩
    simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- The tube of radius `r/4` around finitely many bounded line sections, intersected with `S`,
has an open radius-`r` cover with centers on `S`. -/
theorem exists_cover_finite_line_tube {E ι : Type*} [MetricSpace E] [Fintype ι]
    (f : ι → ℝ → E) (hf : ∀ i, Isometry (f i)) (z : E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (S : Set E) :
    ∃ centers : Finset E, (↑centers : Set E) ⊆ S ∧
      (centers.card : ℝ) ≤ (Fintype.card ι : ℝ) * (16 * R / r + 1) ∧
      S ∩ tube (⋃ i, range (f i) ∩ closedBall z R) (r/4) ⊆ ⋃ c ∈ centers, ball c r := by
  classical
  choose C hCard hCover using fun i => exists_cover_bounded_line (f i) (hf i) z hR
    (show 0 < r/4 by positivity)
  let net := Finset.univ.biUnion C
  have hNetCard : (net.card : ℝ) ≤ (Fintype.card ι : ℝ) * (16 * R / r + 1) := by
    have h := Finset.card_biUnion_le (s := (Finset.univ : Finset ι)) (t := C)
    have hReal : (net.card : ℝ) ≤ ∑ i, ((C i).card : ℝ) := by exact_mod_cast h
    refine hReal.trans ?_
    have hBound i : ((C i).card : ℝ) ≤ 16 * R / r + 1 := (hCard i).trans_eq (by ring)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hBound i
  let good := net.filter fun c => (S ∩ ball c (r/2)).Nonempty
  have hgood (c : ↥good) : (S ∩ ball (c : E) (r/2)).Nonempty := (Finset.mem_filter.mp c.property).2
  choose p hp₁ hp₂ using hgood
  let centers := good.attach.image p
  refine ⟨centers, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp₁ c
  · have hcard := Finset.card_image_le (f := p) (s := good.attach)
    rw [Finset.card_attach] at hcard
    have hcard' : (centers.card : ℝ) ≤ net.card := by
      exact_mod_cast hcard.trans (Finset.card_filter_le _ _)
    exact hcard'.trans hNetCard
  · rintro x ⟨hx, hxTube⟩
    obtain ⟨y, hy, hxy⟩ := mem_tube.mp hxTube
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hCover i hyi)
    have hxc : x ∈ ball c (r/2) := by
      have hyc' := mem_ball.mp hyc
      exact mem_ball.mpr (by linarith only [dist_triangle x y c, hxy, hyc'])
    have hcNet : c ∈ net := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
    let ci : ↥good := ⟨c, Finset.mem_filter.mpr ⟨hcNet, x, hx, hxc⟩⟩
    refine mem_iUnion₂.mpr ⟨p ci, Finset.mem_image.mpr ⟨ci, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hpc := mem_ball.mp (hp₂ ci)
    change dist (p ci) c < r/2 at hpc
    rw [dist_comm] at hpc
    exact mem_ball.mpr (by linarith only [dist_triangle x c (p ci), mem_ball.mp hxc, hpc])

/-- Pass a uniform bound on the balls of a finite cover to the mass of the covered set. -/
theorem measureReal_le_card_mul_of_ball_cover {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {A S : Set E} {centers : Finset E} {r M : ℝ}
    (hCenters : (↑centers : Set E) ⊆ S) (hCover : A ⊆ ⋃ c ∈ centers, ball c r)
    (hμ : ∀ c ∈ S, μ.real (ball c r) ≤ M) : μ.real A ≤ (centers.card : ℝ) * M := by
  refine (measureReal_mono hCover (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le centers _).trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum fun c hc => hμ c (hCenters hc))

end ABG4.FiniteLineTubeCover
