module

public import ABG5.CapHoles
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
namespace ABG5
open Harmonic Set Metric
open scoped Topology

/-- Descend vertically from an anchor. -/
def down {n : ℕ} (x : Ambient (n+1)) (h : ℝ) : Ambient (n+1) :=
  WithLp.toLp 2 (Fin.snoc (dropLast x).ofLp (x (Fin.last n)-h))

theorem down_last {n : ℕ} (x : Ambient (n+1)) (h : ℝ) : down x h (Fin.last n) = x (Fin.last n)-h := by
  simp [down]
theorem down_drop {n : ℕ} (x : Ambient (n+1)) (h : ℝ) : dropLast (down x h) = dropLast x := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [down,dropLast]
theorem down_dist {n : ℕ} (x : Ambient (n+1)) (h : ℝ) (hh : 0 ≤ h) : dist (down x h) x = h := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_castSucc]
  simp [down,dropLast,abs_of_nonneg hh,Real.sqrt_sq hh]

/-- Near a wall, the common Lipschitz undergraph alone supplies a full
exterior ball, regardless of the detailed shapes of all enclosed bulges. -/
theorem near_wall_ball {n : ℕ} (U : Set (Ambient (n+1))) (g : Ambient n → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hg : ∀ u v, g u-g v ≤ K*dist u v)
    (henv : ∀ u ∈ U, -g (dropLast u) ≤ u (Fin.last n))
    (x : Ambient (n+1)) (hx : x (Fin.last n) ≤ 0) {r : ℝ} (hr : 0 < r)
    (hwall : g (dropLast x) ≤ r/4) :
    ∃ z, dist z x ≤ r ∧ ball z (r/(4*(1+K))) ⊆ Uᶜ := by
  let z := down x (r/2)
  refine ⟨z,(down_dist _ _ (by positivity)).trans_le (by linarith),?_⟩
  intro y hy hyU
  have hy' : dist y z < r/(4*(1+K)) := hy
  have hκ : 0 < 4*(1+K) := by positivity
  have hsmall := (lt_div_iff₀ hκ).mp hy'
  have hbase : dist (dropLast y) (dropLast x) ≤ dist y z := by simpa [z,down_drop] using dropLast_dist_le y z
  have hheight : y (Fin.last n) - z (Fin.last n) ≤ dist y z :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using PiLp.dist_apply_le y z (Fin.last n))
  rw [show z (Fin.last n) = x (Fin.last n)-r/2 from down_last ..] at hheight
  have henv' := henv y hyU
  have hgg := (hg (dropLast y) (dropLast x)).trans (mul_le_mul_of_nonneg_left hbase hK)
  nlinarith

/-- The horizontal footprint supports of distinct bulges are disjoint. -/
def sliceFluid {E ι : Type*} (H : Set E) (F : ι → Set E) : Set E :=
  H ∪ ⋃ i, F i

/-- At large depth relative to the mesh, only one predecessor cell can meet
the enlarged comparison ball. Near a wall the common vertical bound suffices.
This gives a uniform exterior ball for an arbitrary array of disjoint cells. -/
theorem fixed_slice_exterior_ball {n : ℕ} {ι : Type*}
    (H : Set (Ambient (n+1))) (F : ι → Set (Ambient (n+1))) (Q : ι → Set (Ambient n))
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i y, y ∈ F i → dropLast y ∈ Q i)
    (g : Ambient n → ℝ) {K : ℝ} (hK : 0 ≤ K) (hg : ∀ u v, g u-g v ≤ K*dist u v)
    (henv : ∀ y ∈ sliceFluid H F, -g (dropLast y) ≤ y (Fin.last n))
    (hwall : ∀ u, 0 < g u → ∃ i, ∀ v ∉ Q i, 8*g u ≤ dist v u)
    (x : Ambient (n+1)) (hx : x ∈ frontier (sliceFluid H F)) (ht : x (Fin.last n) ≤ 0)
    {r a : ℝ} (hr : 0 < r) (ha : a ≤ 1)
    (hmodel : ∀ i, x ∈ frontier (H ∪ F i) →
      ∃ z, dist z x ≤ r ∧ ball z (a*r) ⊆ (H ∪ F i)ᶜ) :
    ∃ z, dist z x ≤ r ∧ ball z (min a (1/(4*(1+K)))*r) ⊆ (sliceFluid H F)ᶜ := by
  by_cases hnear : g (dropLast x) ≤ r/4
  · obtain ⟨z,hz,hh⟩ := near_wall_ball _ _ hK hg henv x ht hr hnear
    refine ⟨z,hz,(ball_subset_ball ?_).trans hh⟩
    simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right (min_le_right a (1/(4*(1+K)))) hr.le
  · obtain ⟨i,hi⟩ := hwall (dropLast x) (by linarith)
    let B := ball x (2*r)
    have hloc {y} (hy : y ∈ B) : y ∈ sliceFluid H F ↔ y ∈ H ∪ F i := by
      have hh : dropLast y ∈ Q i := by
        by_contra hv
        have hlow := (hi (dropLast y) hv).trans (dropLast_dist_le y x)
        change dist y x < 2*r at hy
        linarith
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          by_cases hji : j=i
          · exact Or.inr (hji ▸ hj)
          · exact (Set.disjoint_left.mp (hdis hji) (hsupp _ _ hj) hh).elim
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
    have heq : sliceFluid H F ∩ B = (H ∪ F i) ∩ B := by
      ext y
      exact ⟨fun h => ⟨(hloc h.2).mp h.1,h.2⟩,fun h => ⟨(hloc h.2).mpr h.1,h.2⟩⟩
    have hBo : IsOpen B := isOpen_ball
    have heqfr : frontier (sliceFluid H F) ∩ B = frontier (H ∪ F i) ∩ B := by
      rw [← frontier_inter_open_inter hBo,heq,frontier_inter_open_inter hBo]
    have hmem : x ∈ frontier (sliceFluid H F) ∩ B := ⟨hx,mem_ball_self (by positivity)⟩
    rw [heqfr] at hmem
    obtain ⟨z,hz,hh⟩ := hmodel i hmem.1
    refine ⟨z,hz,?_⟩
    intro y hy hf
    have hsmall : dist y z < a*r := lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right (min_le_left ..) hr.le)
    have hyB : y ∈ B := by
      change dist y x < 2*r
      exact (dist_triangle y z x).trans_lt (by linarith [mul_le_mul_of_nonneg_right ha hr.le])
    exact hh hsmall ((hloc hyB).mp hf)

/-- At every horizontal point there is at most one active wall distance.
Outside the cells the envelope vanishes. -/
noncomputable def wallEnvelope {E ι : Type*} [PseudoMetricSpace E]
    (Q : ι → Set E) (x : E) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ Q i then infDist x (Q h.choose)ᶜ / 8 else 0

theorem wallEnvelope_at {E ι : Type*} [PseudoMetricSpace E] (Q : ι → Set E)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) {i x} (hx : x ∈ Q i) :
    wallEnvelope Q x = infDist x (Q i)ᶜ / 8 := by
  classical
  have h : ∃ j, x ∈ Q j := ⟨i,hx⟩
  have he : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hdis hn) h.choose_spec hx
  simp [wallEnvelope,h,he]

theorem wallEnvelope_nonneg {E ι : Type*} [PseudoMetricSpace E] (Q : ι → Set E) (u : E) :
    0 ≤ wallEnvelope Q u := by
  classical
  unfold wallEnvelope
  split
  · exact div_nonneg infDist_nonneg (by norm_num)
  · exact le_rfl

theorem wallEnvelope_lipschitz {E ι : Type*} [PseudoMetricSpace E] (Q : ι → Set E)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (u v : E) :
    wallEnvelope Q u-wallEnvelope Q v ≤ (1/8:ℝ)*dist u v := by
  classical
  by_cases h : ∃ i, u ∈ Q i
  · obtain ⟨i,hu⟩ := h
    rw [wallEnvelope_at Q hdis hu]
    by_cases hv : v ∈ Q i
    · rw [wallEnvelope_at Q hdis hv]
      have hl := (lipschitz_infDist_pt (Q i)ᶜ).dist_le_mul u v
      simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hl
      linarith [(le_abs_self _).trans hl]
    · have hdist : infDist u (Q i)ᶜ ≤ dist u v := infDist_le_dist_of_mem hv
      linarith [wallEnvelope_nonneg Q v]
  · have hz : wallEnvelope Q u = 0 := by simp [wallEnvelope,h]
    rw [hz]
    linarith [wallEnvelope_nonneg Q v,dist_nonneg (x:=u) (y:=v)]

theorem wallEnvelope_clearance {E ι : Type*} [PseudoMetricSpace E] (Q : ι → Set E)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (u : E)
    (hu : 0 < wallEnvelope Q u) : ∃ i, ∀ v ∉ Q i, 8*wallEnvelope Q u ≤ dist v u := by
  classical
  by_cases h : ∃ i, u ∈ Q i
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun v hv => ?_⟩
    rw [wallEnvelope_at Q hdis hi,dist_comm v]
    linarith [show infDist u (Q i)ᶜ ≤ dist u v from infDist_le_dist_of_mem hv]
  · simp [wallEnvelope,h] at hu

/-- Explicit aperture for a disjoint predecessor array with the physical
one-eighth wall-height bound. Only isolated-site corkscrews are used. -/
theorem disjoint_array_hole {n : ℕ} {ι : Type*}
    (H : Set (Ambient (n+1))) (F : ι → Set (Ambient (n+1))) (Q : ι → Set (Ambient n))
    (hH : ∀ x ∈ H, 0 ≤ x (Fin.last n))
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i y, y ∈ F i → dropLast y ∈ Q i)
    (hdepth : ∀ i y, y ∈ F i → -(infDist (dropLast y) (Q i)ᶜ / 8) ≤ y (Fin.last n))
    (x : Ambient (n+1)) (hx : x ∈ frontier (sliceFluid H F)) (ht : x (Fin.last n) ≤ 0)
    {r a : ℝ} (hr : 0 < r) (ha : a ≤ 1) (hmodel : ∀ i, x ∈ frontier (H ∪ F i) →
      ∃ z, dist z x ≤ r ∧ ball z (a*r) ⊆ (H ∪ F i)ᶜ) :
    ∃ z, dist z x ≤ r ∧ ball z (min a (2/9)*r) ⊆ (sliceFluid H F)ᶜ := by
  have henv : ∀ y ∈ sliceFluid H F, -wallEnvelope Q (dropLast y) ≤ y (Fin.last n) := by
    intro y hy
    rcases hy with h | h
    · linarith [wallEnvelope_nonneg Q (dropLast y),hH y h]
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [wallEnvelope_at Q hdis (hsupp i y hi)]
      exact hdepth i y hi
  have hh := fixed_slice_exterior_ball H F Q hdis hsupp (wallEnvelope Q)
    (show (0:ℝ) ≤ 1/8 by norm_num) (wallEnvelope_lipschitz Q hdis) henv
    (wallEnvelope_clearance Q hdis) x hx ht hr ha hmodel
  norm_num at hh ⊢
  exact hh

end ABG5
