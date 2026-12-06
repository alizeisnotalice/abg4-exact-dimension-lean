module

public import ABG5.MovingGrid
public import ABG5.Projection

@[expose] public section
namespace ABG5
open Set Harmonic Metric Filter
open scoped Topology

/-- An upper envelope for the fluid of a capped slab. H is the fixed fluid
phase, and the footprint in each microcell is swept by the same scale p.
Closed envelopes may include collapsed centres at the cap tip. -/
def capSlice {E ι : Type*} [AddCommGroup E] [Module ℝ E] (H : Set E)
    (c : ι → E) (K : ι → Set E) (p : ℝ → ℝ) (y : ℝ) : Set E :=
  H ∪ {x | ∃ i u, u ∈ K i ∧ x = c i + p y • u}

/-- Fluid points at any height admit companions at a prescribed height even
at the cap tip. The bound is independent of the number of microcells. -/
theorem cap_slice_transport {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Set E) (c : ι → E) (K : ι → Set E) (p : ℝ → ℝ)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (hp : ∀ y t, |p y-p t| ≤ M*|y-t|) {y t : ℝ} {x : E}
    (hx : x ∈ capSlice H c K p y) :
    ∃ x' ∈ capSlice H c K p t, dist x x' ≤ R*M*|y-t| := by
  rcases hx with h | ⟨i,u,hu,rfl⟩
  · exact ⟨x,Or.inl h,by simp; positivity⟩
  · refine ⟨c i+p t • u,Or.inr ⟨i,u,hu,rfl⟩,?_⟩
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (M*|y-t|)*R := mul_le_mul (hp y t) (hK i u hu) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Deleting one coordinate is 1-Lipschitz in the Euclidean metric. -/
theorem dropLast_dist_le {n : ℕ} (x y : Ambient (n+1)) :
    dist (dropLast x) (dropLast y) ≤ dist x y := by
  have hsq : dist (dropLast x) (dropLast y)^2 ≤ dist x y^2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,Fin.sum_univ_castSucc]
    have ht : 0 ≤ dist (x (Fin.last n)) (y (Fin.last n))^2 := sq_nonneg _
    exact le_add_of_nonneg_right ht
  nlinarith [dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=dropLast x) (y:=dropLast y)]

/-- A genuine horizontal exterior ball at the reference slice gives a
Euclidean exterior ball for the whole capped slab, with an explicit radius
loss depending only on the displacement Lipschitz constant. -/
theorem cap_exterior_ball {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (p : ℝ → ℝ)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (hp : ∀ y t, |p y-p t| ≤ M*|y-t|)
    (U : Set (Ambient (n+1)))
    (hU : ∀ x ∈ U, dropLast x ∈ capSlice H c K p (x (Fin.last n)))
    (z : Ambient (n+1)) (a : ℝ)
    (hole : ball (dropLast z) a ⊆ (capSlice H c K p (z (Fin.last n)))ᶜ) :
    ball z (a/(1+R*M)) ⊆ Uᶜ := by
  intro x hx hxu
  have hz : dist x z < a/(1+R*M) := hx
  have hg : 0 < 1+R*M := by positivity
  obtain ⟨x',hx',hnear⟩ := cap_slice_transport H c K p hR hM hK hp (t := z (Fin.last n)) (hU x hxu)
  have hy : |x (Fin.last n)-z (Fin.last n)| ≤ dist x z := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le x z (Fin.last n)
  have hbase := dropLast_dist_le x z
  have hdist : dist x' (dropLast z) < a := by
    calc
      _ ≤ dist x' (dropLast x) + dist (dropLast x) (dropLast z) := dist_triangle _ _ _
      _ ≤ R*M*dist x z + dist x z := by
        rw [dist_comm x']
        exact add_le_add (hnear.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hR hM))) hbase
      _ = dist x z*(1+R*M) := by ring
      _ < a := (lt_div_iff₀ hg).mp hz
  exact hole hdist hx'

/-- The affine caps and the flat middle piece in the actual G26 amplitude. -/
noncomputable def capAmplitude (lo hi width y : ℝ) : ℝ :=
  max (min ((min (y-lo) (hi-y))/width) 1) 0

theorem capAmplitude_lipschitz (lo hi : ℝ) {width : ℝ} (hw : 0 < width) (y t : ℝ) :
    |capAmplitude lo hi width y-capAmplitude lo hi width t| ≤ width⁻¹*|y-t| := by
  let u := min (y-lo) (hi-y)
  let v := min (t-lo) (hi-t)
  have huv : |u-v| ≤ |y-t| := by
    have h := abs_min_sub_min_le_max (y-lo) (hi-y) (t-lo) (hi-t)
    rwa [show y-lo-(t-lo)=y-t by ring, show hi-y-(hi-t)= -(y-t) by ring,abs_neg,max_self] at h
  have hc : |min (u/width) 1-min (v/width) 1| ≤ |u/width-v/width| := by
    simpa using abs_min_sub_min_le_max (u/width) 1 (v/width) 1
  apply (abs_max_sub_max_le_abs _ _ 0).trans (hc.trans ?_)
  rw [← sub_div, abs_div, abs_of_pos hw, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left huv (inv_nonneg.mpr hw.le)

/-- Insert a prescribed horizontal centre at the last coordinate of an anchor. -/
def atHeight {n : ℕ} (u : Ambient n) (x : Ambient (n+1)) : Ambient (n+1) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp (x (Fin.last n)))

theorem atHeight_drop {n : ℕ} (u : Ambient n) (x : Ambient (n+1)) :
    dropLast (atHeight u x) = u := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [atHeight,dropLast]

theorem atHeight_dist {n : ℕ} (u : Ambient n) (x : Ambient (n+1)) :
    dist (atHeight u x) x = dist u (dropLast x) := by
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_castSucc]
  simp [atHeight,dropLast]

/-- All uniform fixed-slice holes transfer to the Euclidean swept geometry,
including the tip and junctions. These are exactly the exterior scales consumed
by the moving-grid Brownian estimate. -/
theorem cap_hole_scales {n : ℕ} {ι : Type*} (H : Set (Ambient n)) (c : ι → Ambient n)
    (K : ι → Set (Ambient n)) {R : ℝ} (hR : 0 ≤ R) (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (lo hi width : ℝ) (hw : 0 < width) (U : Set (Ambient (n+1)))
    (hU : ∀ x ∈ U, dropLast x ∈ capSlice H c K (capAmplitude lo hi width) (x (Fin.last n)))
    (x : Ambient (n+1)) (a r L : ℝ) (N : ℕ)
    (hholes : HoleScales (capSlice H c K (capAmplitude lo hi width) (x (Fin.last n)))
      (dropLast x) a r L N) : HoleScales U x (a/(1+R/width)) r L N := by
  intro j hj
  obtain ⟨z,hz,hs⟩ := hholes j hj
  refine ⟨atHeight z x,(atHeight_dist z x).trans_le hz,?_⟩
  have hole : ball (dropLast (atHeight z x)) (a*(r*L^j)) ⊆
      (capSlice H c K (capAmplitude lo hi width) ((atHeight z x) (Fin.last n)))ᶜ := by
    rw [atHeight_drop]
    simpa [atHeight] using hs
  have hh := cap_exterior_ball H c K _ hR (inv_nonneg.mpr hw.le) hK
    (capAmplitude_lipschitz lo hi hw) U hU (atHeight z x) _ hole
  convert hh using 2
  ring

/-- Thickening the fluid phase by at most half the smallest hole radius
retains half the exterior aperture simultaneously on every tested shell. -/
theorem hole_scales_of_shadow {n : ℕ} {F U : Set (Ambient n)} {x : Ambient n}
    {a r L h : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hL : 1 ≤ L) (K : ℕ)
    (hold : HoleScales F x a r L K) (hsmall : h ≤ a*r/2)
    (hshadow : ∀ y ∈ U, ∃ z ∈ closure F, dist z y ≤ h) :
    HoleScales U x (a/2) r L K := by
  intro j hj
  obtain ⟨z,hz,hball⟩ := hold j hj
  refine ⟨z,hz,?_⟩
  intro y hy hyU
  obtain ⟨v,hv,hd⟩ := hshadow y hyU
  have hfree : Disjoint (ball z (a*(r*L^j))) (closure F) :=
    (Set.disjoint_left.mpr (fun _ hh hh' => hball hh hh')).closure_right isOpen_ball
  apply Set.disjoint_left.mp hfree _ hv
  have hge : a*r ≤ a*(r*L^j) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg ha hr) (one_le_pow₀ hL)
  have hy' : dist y z < a/2*(r*L^j) := hy
  calc
    dist v z ≤ dist v y + dist y z := dist_triangle _ _ _
    _ < a*(r*L^j) := by linarith

/-- The new phase may be described by actual finite or limiting reset
addresses with geometric step bounds. No NTA assumption on the repeated
domain is needed to preserve its frozen exterior balls at the tested scales. -/
theorem reset_hole_scales {n : ℕ} {F U : Set (Ambient n)} {x : Ambient n}
    {a r L H q : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hL : 1 ≤ L)
    (hq : q < 1) (K : ℕ) (hold : HoleScales F x a r L K)
    (budget : H/(1-q) ≤ a*r/2)
    (addresses : ∀ y ∈ U, ∃ f : ℕ → Ambient n, f 0 ∈ closure F ∧
      Tendsto f atTop (𝓝 y) ∧ ∀ j, dist (f j) (f (j+1)) ≤ H*q^j) :
    HoleScales U x (a/2) r L K := by
  apply hole_scales_of_shadow ha hr hL K hold budget
  intro y hy
  obtain ⟨f,hf,hl,hd⟩ := addresses y hy
  exact ⟨f 0,hf,dist_le_of_le_geometric_of_tendsto₀ q H hq hd hl⟩

end ABG5
