module

public import ABG5.ResetHoles
public import ABG5.SliceHoles

@[expose] public section
namespace ABG5
open Harmonic Set Metric

/-- The actual open section, with no fluid added by a collapsed prototype. -/
def physicalCapSlice {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (H : Set E) (c : ι → E) (K : ι → Set E) (p : ℝ → ℝ) (t : ℝ) : Set E :=
  H ∪ {u | 0 < p t ∧ ∃ i v, v ∈ K i ∧ u = c i + p t • v}

/-- The frozen swept fluid in physical coordinates, with the transverse
height as its last coordinate. -/
def sweptCap {n : ℕ} {ι : Type*} (H : Set (Ambient n)) (c : ι → Ambient n)
    (K : ι → Set (Ambient n)) (p : ℝ → ℝ) : Set (Ambient (n+1)) :=
  {x | dropLast x ∈ physicalCapSlice H c K p (x (Fin.last n))}

theorem sweptCap_open {n : ℕ} {ι : Type*} (H : Set (Ambient n)) (c : ι → Ambient n)
    (K : ι → Set (Ambient n)) (p : ℝ → ℝ)
    (hH : IsOpen H) (hK : ∀ i, IsOpen (K i)) (hp : Continuous p) :
    IsOpen (sweptCap H c K p) := by
  let t := fun x : Ambient (n+1) => p (x (Fin.last n))
  have ht : Continuous t := hp.comp (PiLp.continuous_apply _ _ (Fin.last n))
  let A := {x | 0 < t x}
  have hA : IsOpen A := isOpen_lt continuous_const ht
  let f := fun i (x : Ambient (n+1)) => (t x)⁻¹ • (dropLast x - c i)
  have hf : ∀ i, ContinuousOn (f i) A := by
    intro i
    exact (ht.continuousOn.inv₀ (fun x hx => (show 0 < t x from hx).ne')).smul
      ((continuous_dropLast n).sub continuous_const).continuousOn
  have hsite : ∀ i, IsOpen (A ∩ f i ⁻¹' K i) :=
    fun i => (hf i).isOpen_inter_preimage hA (hK i)
  have heq : sweptCap H c K p = dropLast ⁻¹' H ∪ ⋃ i, A ∩ f i ⁻¹' K i := by
    ext x
    change dropLast x ∈ H ∨
        (0 < t x ∧ ∃ i v, v ∈ K i ∧ dropLast x = c i + t x • v) ↔
      dropLast x ∈ H ∨ x ∈ ⋃ i, A ∩ f i ⁻¹' K i
    apply or_congr_right
    constructor
    · rintro ⟨htx, i, v, hv, hx⟩
      refine mem_iUnion.mpr ⟨i, htx, ?_⟩
      change (t x)⁻¹ • (dropLast x - c i) ∈ K i
      rwa [hx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htx.ne', one_smul]
    · intro hx
      obtain ⟨i, hh, hi⟩ := mem_iUnion.mp hx
      have htx : 0 < t x := hh
      refine ⟨htx, i, f i x, hi, ?_⟩
      dsimp [f]
      rw [smul_smul, mul_inv_cancel₀ htx.ne', one_smul, add_sub_cancel]
  rw [heq]
  exact (hH.preimage (continuous_dropLast n)).union (isOpen_iUnion hsite)

/-- At the tip the discarded centres already belong to the closure of the
flat phase. Hence taking a closure of the fluid agrees with the envelope. -/
theorem physicalCapSlice_closure {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (p : ℝ → ℝ) (t : ℝ)
    (hp : 0 ≤ p t) (hc : ∀ i, (K i).Nonempty → c i ∈ closure H) :
    closure (physicalCapSlice H c K p t) = closure (capSlice H c K p t) := by
  apply le_antisymm
  · exact closure_mono (by rintro x (hx | ⟨_, hx⟩); exacts [Or.inl hx, Or.inr hx])
  · apply closure_minimal _ isClosed_closure
    by_cases h : 0 < p t
    · exact fun x hx => subset_closure (by
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩)
    · have hz : p t = 0 := le_antisymm (le_of_not_gt h) hp
      apply subset_trans _ (closure_mono (fun x hx => Or.inl hx))
      rintro x (hx | ⟨i, v, hv, rfl⟩)
      · exact subset_closure hx
      · simpa [hz] using hc i ⟨v, hv⟩

/-- The horizontal projection of a boundary anchor belongs to the closure
of the envelope at its own height, even if nearby heights approach a tip. -/
theorem capSlice_closure_tag {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (p : ℝ → ℝ)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (hp : ∀ y t, |p y - p t| ≤ M * |y - t|)
    {U : Set (Ambient (n+1))}
    (hU : ∀ x ∈ U, dropLast x ∈ capSlice H c K p (x (Fin.last n)))
    {x : Ambient (n+1)} (hx : x ∈ closure U) :
    dropLast x ∈ closure (capSlice H c K p (x (Fin.last n))) := by
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  have hC : 0 < 1 + R * M := by positivity
  obtain ⟨y, hy, hd⟩ := hx (ε / (1 + R * M)) (div_pos hε hC)
  obtain ⟨v, hv, hnear⟩ := cap_slice_transport H c K p hR hM hK hp
    (t := x (Fin.last n)) (hU y hy)
  refine ⟨v, hv, ?_⟩
  have hheight : |y (Fin.last n) - x (Fin.last n)| ≤ dist y x := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le y x (Fin.last n)
  have hyx : dist y x < ε / (1 + R * M) := by
    simpa only [dist_comm] using hd
  calc
    dist (dropLast x) v ≤ dist (dropLast x) (dropLast y) + dist (dropLast y) v :=
      dist_triangle _ _ _
    _ ≤ dist y x + R * M * dist y x :=
      add_le_add ((dropLast_dist_le x y).trans_eq (dist_comm x y))
        (hnear.trans (mul_le_mul_of_nonneg_left hheight (mul_nonneg hR hM)))
    _ = dist y x * (1 + R * M) := by ring
    _ < ε := (lt_div_iff₀ hC).mp hyx

/-- At a frozen cap boundary, the actual slice has a genuine boundary
anchor. The statement includes both ramp junctions and zero-amplitude tips. -/
theorem sweptCap_frontier_tag {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) {R : ℝ} (hR : 0 ≤ R)
    (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (hc : ∀ i, (K i).Nonempty → c i ∈ closure H)
    (hH : IsOpen H) (hKo : ∀ i, IsOpen (K i))
    (lo hi : ℝ) {width : ℝ} (hw : 0 < width)
    {x : Ambient (n+1)} (hx : x ∈ frontier (sweptCap H c K (capAmplitude lo hi width))) :
    dropLast x ∈ frontier
      (physicalCapSlice H c K (capAmplitude lo hi width) (x (Fin.last n))) := by
  let p := capAmplitude lo hi width
  have hp : Continuous p :=
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id) |>.div_const
      width |>.min continuous_const |>.max continuous_const)
  have ho := sweptCap_open H c K p hH hKo hp
  have hxc : x ∈ closure (sweptCap H c K p) := frontier_subset_closure hx
  have hclosed := capSlice_closure_tag H c K p hR (inv_nonneg.mpr hw.le) hK
    (capAmplitude_lipschitz lo hi hw)
    (U := sweptCap H c K p)
    (by
      intro z hz
      rcases hz with hz | ⟨_, hz⟩
      · exact Or.inl hz
      · exact Or.inr hz) hxc
  refine ⟨?_, fun hm => hx.2 ?_⟩
  · rw [physicalCapSlice_closure H c K p _ (le_max_right ..) hc]
    exact hclosed
  · rw [ho.interior_eq]
    change dropLast x ∈ physicalCapSlice H c K p (x (Fin.last n))
    exact interior_subset hm

end ABG5
