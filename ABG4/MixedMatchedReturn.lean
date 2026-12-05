module

public import ABG4.MixedPrefixGeometry
public import ABG4.MixedOutwardPhaseModels
public import ABG5.SimilarityReturnWindows

@[expose] public section

/-! The comparison acts between the original physical roots. The two
normalized Brownian entrance measures are formed before transporting the
source measure by the similarity. -/

namespace ABG4.MixedMatchedReturn

open Set Metric MeasureTheory Harmonic
open ABG4.OrganizedSites ABG4.PhysicalStage ABG4.PhysicalMixedLayout ABG4.RoundedGenerator
open ABG4.MixedPhaseGeometry ABG4.MixedPrefixGeometry ABG4.SixFaces

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

variable {t : Ambient 2 → ℝ}

abbrev Address (t : Ambient 2 → ℝ) (p : ℝ) := (rules (roundedNodeHeight t) p).Address

theorem actual_open (B : GeneratorBounds t) (p : ℝ) :
    IsOpen (horizontalRoot (mixedGraft B p)) :=
  (mixedGraft_topology B p).2.2.2.1

/-- Label agreement through the length of a word transports validity
between the two shifted schedules. -/
theorem suffix_valid_iff (h : NodeIndex → ℝ) {p q : ℝ} {i j : ℕ}
    (w : Word (count h)) (hmatch : ∀ k < w.length, highLabel p (i+k) ↔ highLabel q (j+k)) :
    Valid (suffixRules h p i).allowed w ↔ Valid (suffixRules h q j).allowed w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => .root, fun _ => .root⟩
  | append_singleton w a ih =>
    have hprefix : ∀ k < w.length, highLabel p (i+k) ↔ highLabel q (j+k) := by
      intro k hk
      exact hmatch k (by simpa using hk.trans (Nat.lt_succ_self w.length))
    have hlast := hmatch w.length (by simp)
    rw [Valid.append_singleton_iff, Valid.append_singleton_iff, ih hprefix]
    change _ ∧ ((mark h a).high ↔ highLabel p (i+w.length)) ↔
      _ ∧ ((mark h a).high ↔ highLabel q (j+w.length))
    rw [hlast]

private theorem addressCap_eq_of_matching (B : GeneratorBounds t) {p q : ℝ} {i j : ℕ}
    (w : Word (count (roundedNodeHeight t)))
    (h : highLabel p (i+w.length) ↔ highLabel q (j+w.length)) :
    addressCap B p i w = addressCap B q j w := by
  classical
  by_cases hp : highLabel p (i+w.length)
  · simp only [addressCap, profileAt, ite_eq_left hp, ite_eq_left (h.mp hp)]
  · simp only [addressCap, profileAt, ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

/-- A finite agreement includes the cap at each retained depth. The
remaining caps can be handled by their actual support in the window. -/
theorem suffixRoot_inter_eq_of_finite_match (B : GeneratorBounds t) {p q : ℝ} {i j N : ℕ}
    {U : Set (Ambient 3)}
    (hmatch : ∀ k ≤ N, highLabel p (i+k) ↔ highLabel q (j+k))
    (htailP : ∀ w : (suffixRules (roundedNodeHeight t) p i).Address, N < w.val.length →
      Disjoint U (addressCap B p i w.val))
    (htailQ : ∀ w : (suffixRules (roundedNodeHeight t) q j).Address, N < w.val.length →
      Disjoint U (addressCap B q j w.val)) :
    suffixRoot B p i ∩ U = suffixRoot B q j ∩ U := by
  have inclusion (a b : ℝ) (l m : ℕ)
      (hm : ∀ k ≤ N, highLabel a (l+k) ↔ highLabel b (m+k))
      (ht : ∀ w : (suffixRules (roundedNodeHeight t) a l).Address, N < w.val.length →
        Disjoint U (addressCap B a l w.val)) :
      suffixRoot B a l ∩ U ⊆ suffixRoot B b m ∩ U := by
    rintro x ⟨hx, hU⟩
    refine ⟨?_, hU⟩
    rcases hx with hUpper | hGraft
    · exact Or.inl hUpper
    · refine Or.inr ?_
      obtain ⟨w, hw⟩ := mem_iUnion.mp hGraft
      have hle : w.val.length ≤ N := le_of_not_gt (fun hn => Set.disjoint_left.mp (ht w hn) hU hw)
      have hv := (suffix_valid_iff (roundedNodeHeight t) w.val
        (fun k hk => hm k (hk.le.trans hle))).mp w.property
      exact mem_iUnion.mpr ⟨⟨w.val, hv⟩, addressCap_eq_of_matching B w.val (hm _ hle) ▸ hw⟩
  exact Subset.antisymm (inclusion p q i j hmatch htailP)
    (inclusion q p j i (fun k hk => (hmatch k hk).symm) htailQ)

/-- When two shifted schedules match at every depth, their actual suffix
domains agree globally. -/
theorem suffixRoot_eq_of_match (B : GeneratorBounds t) {p q : ℝ} {i j : ℕ}
    (hmatch : ∀ k, highLabel p (i+k) ↔ highLabel q (j+k)) :
    suffixRoot B p i = suffixRoot B q j := by
  have inclusion (a b : ℝ) (l m : ℕ)
      (hm : ∀ k, highLabel a (l+k) ↔ highLabel b (m+k)) :
      suffixRoot B a l ⊆ suffixRoot B b m := by
    rintro x (hUpper | hGraft)
    · exact Or.inl hUpper
    · refine Or.inr ?_
      obtain ⟨w, hw⟩ := mem_iUnion.mp hGraft
      have hv := (suffix_valid_iff (roundedNodeHeight t) w.val (fun k _ => hm k)).mp w.property
      exact mem_iUnion.mpr ⟨⟨w.val, hv⟩, addressCap_eq_of_matching B w.val (hm _) ▸ hw⟩
  exact Subset.antisymm (inclusion p q i j hmatch)
    (inclusion q p j i (fun k => (hmatch k).symm))

/-- The transport between two physical placements has the ratio of their
exact octadic scales. -/
def relativeScale {p q : ℝ} (a : Address t p) (b : Address t q) : ℝ :=
  prefixScale p a / prefixScale q b

theorem relativeScale_pos {p q : ℝ} (a : Address t p) (b : Address t q) :
    0 < relativeScale a b :=
  div_pos (prefixScale_pos p a) (prefixScale_pos q b)

def relativeFrame {p q : ℝ} (a : Address t p) (b : Address t q) :
    Ambient 3 ≃ₗᵢ[ℝ] Ambient 3 :=
  (wordPlacement (roundedNodeHeight t) b.val).frame.symm.trans
    (wordPlacement (roundedNodeHeight t) a.val).frame

def relativeTranslation {p q : ℝ} (a : Address t p) (b : Address t q) : Ambient 3 :=
  (wordPlacement (roundedNodeHeight t) a.val).center -
    relativeScale a b • relativeFrame a b (wordPlacement (roundedNodeHeight t) b.val).center

def relativeSimilarity {p q : ℝ} (a : Address t p) (b : Address t q) :
    Ambient 3 ≃ₜ Ambient 3 :=
  exitSimilarity (relativeTranslation a b) (relativeScale_pos a b) (relativeFrame a b)

@[simp] theorem relativeScale_mul {p q : ℝ} (a : Address t p) (b : Address t q) :
    relativeScale a b * prefixScale q b = prefixScale p a := by
  exact div_mul_cancel₀ _ (prefixScale_pos q b).ne'

@[simp] theorem relativeSimilarity_prefixChart {p q : ℝ} (a : Address t p)
    (b : Address t q) (x : Ambient 3) :
    relativeSimilarity a b (prefixChart q b x) = prefixChart p a x := by
  let A := wordPlacement (roundedNodeHeight t) a.val
  let B := wordPlacement (roundedNodeHeight t) b.val
  let R := relativeFrame a b
  change A.center - relativeScale a b • R B.center +
    relativeScale a b • R (B.center + prefixScale q b • B.frame x) =
      A.center + prefixScale p a • A.frame x
  have hFrame : R (B.frame x) = A.frame x := by
    simp [R, relativeFrame, A, B]
  rw [map_add, map_smul, hFrame, smul_add, smul_smul, relativeScale_mul]
  abel

/-- Exact common windows of two actual physical roots, expressed using a
single ball in their shared normalized suffix coordinates. -/
theorem actual_common_window {p q : ℝ} (B : GeneratorBounds t) (a : Address t p) (b : Address t q)
    {x : Ambient 3} {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ horizontalPyramid)
    (hx : x ∈ frontier (suffixRoot B q b.val.length))
    (hmatch : suffixRoot B p a.val.length ∩ ball x r = suffixRoot B q b.val.length ∩ ball x r) :
    prefixChart p a x ∈ frontier (horizontalRoot (mixedGraft B p)) ∧
    prefixChart q b x ∈ frontier (horizontalRoot (mixedGraft B q)) ∧
    relativeSimilarity a b '' (horizontalRoot (mixedGraft B q) ∩
      ball (prefixChart q b x) (prefixScale q b*r)) =
      horizontalRoot (mixedGraft B p) ∩ ball (prefixChart p a x) (prefixScale p a*r) := by
  have hfront : frontier (suffixRoot B p a.val.length) ∩ ball x r =
      frontier (suffixRoot B q b.val.length) ∩ ball x r := by
    rw [← frontier_inter_open_inter (s := suffixRoot B p a.val.length) isOpen_ball,
      hmatch, frontier_inter_open_inter isOpen_ball]
  have hxP : x ∈ frontier (suffixRoot B p a.val.length) :=
    ((hfront.symm ▸ ⟨hx, mem_ball_self hr⟩) :
      x ∈ frontier (suffixRoot B p a.val.length) ∩ ball x r).1
  obtain ⟨hfP, hgP⟩ := genuine_return_window B p a hxP hr hball
  obtain ⟨hfQ, hgQ⟩ := genuine_return_window B q b hx hr hball
  refine ⟨hfP, hfQ, ?_⟩
  rw [← (prefixChart q b).image_preimage (horizontalRoot (mixedGraft B q) ∩ _),
    hgQ, image_image, ← hmatch, ← hgP]
  have he : (fun y => relativeSimilarity a b (prefixChart q b y)) = prefixChart p a :=
    funext (relativeSimilarity_prefixChart a b)
  rw [he, (prefixChart p a).image_preimage]

/-- The actual normalized planar entrance law on the ball centered in the
physical copy of a normalized suffix. -/
def actualPatchLaw (B : GeneratorBounds t) {p : ℝ} (a : Address t p)
    (x : Ambient 3) (r : ℝ) : Measure (Ambient 3) :=
  ABG5.normalizeOn (planarEntranceMeasure (actual_open B p))
    ((horizontalRoot (mixedGraft B p))ᶜ ∩ ball (prefixChart p a x) (prefixScale p a*r/2))

/-- At a genuine boundary center the actual patch law has unit mass. -/
theorem actualPatchLaw_isProbabilityMeasure (B : GeneratorBounds t) {p : ℝ}
    (a : Address t p) {x : Ambient 3} {r : ℝ} (hr : 0 < r)
    (hx : prefixChart p a x ∈ frontier (horizontalRoot (mixedGraft B p))) :
    IsProbabilityMeasure (actualPatchLaw B a x r) := by
  let R := prefixScale p a*r
  have hR : 0 < R := mul_pos (prefixScale_pos p a) hr
  let W : ABG5.ReturnWindow 2 :=
    ⟨horizontalRoot (mixedGraft B p), actual_open B p, prefixChart p a x, R, 2*R, by linarith⟩
  have hShape := actual_mixed_outwardPhaseModels B p
  obtain ⟨floor, hFloor⟩ := hShape.lower
  obtain ⟨hK, hM, hε, hεK⟩ := phase_constants
  obtain ⟨_, _, hMass⟩ := ABG5.planarEntranceMeasure_doubling_of_bilateral_phase_models 2 hK hM hε hεK
  have hFloor' : ∀ y ∈ W.domain, -(-floor) ≤ planarHeight y := by simpa only [neg_neg] using hFloor
  have hPos := (hMass W.isOpen_domain hShape.connected hShape.upper hFloor'
    hShape.localModels W.center hx (R/2) (half_pos hR)).1
  let _ := (planarEntranceMeasure_distributionalFlux (H := -floor)
    W.isOpen_domain hShape.upper (by simpa only [planarHeight] using hFloor')).1
  have hFin := (measure_mono (μ := planarEntranceMeasure W.isOpen_domain)
    (ball_subset_closedBall (x := W.center) (ε := R/2))).trans_lt
      ((isCompact_closedBall W.center (R/2)).measure_lt_top
        (μ := planarEntranceMeasure W.isOpen_domain))
  change IsProbabilityMeasure (ABG5.normalizeOn (planarEntranceMeasure W.isOpen_domain) W.innerTarget)
  apply ABG5.normalizeOn_isProbabilityMeasure
  · rw [W.planar_innerTarget_eq_ball hShape.upper hFloor]
    exact hPos
  · rw [W.planar_innerTarget_eq_ball hShape.upper hFloor]
    exact hFin

/-- Uniform two-sided power comparison of the actual patch laws on
matching suffix windows. The enlarged window lives in normalized
coordinates, and each physical ball uses its own prefix scale. -/
theorem actual_power_on_common_suffix :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t) {p q : ℝ}
        (a : Address t p) (b : Address t q) (x : Ambient 3) (r : ℝ), 0 < r →
        ball x (L*r) ⊆ horizontalPyramid → x ∈ frontier (suffixRoot B q b.val.length) →
        suffixRoot B p a.val.length ∩ ball x (L*r) = suffixRoot B q b.val.length ∩ ball x (L*r) →
        ABG5.MeasurePowerBound (actualPatchLaw B a x r)
          ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
        ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
          (actualPatchLaw B a x r) C θ := by
  obtain ⟨hK, hM, hε, hεK⟩ := phase_constants
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ :=
    ABG5.uniform_phase_return_power_comparison_similarity_local 2 hK hM hε hεK
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro t B p q a b x r hr hball hx hmatch
  obtain ⟨_, hxQ, hLocal⟩ := actual_common_window B a b
    (mul_pos (zero_lt_one.trans hL) hr) hball hx hmatch
  have hQ : prefixScale q b*(L*r) = L*(prefixScale q b*r) := by ring
  have hP : prefixScale p a*(L*r) = L*(relativeScale a b*(prefixScale q b*r)) := by
    rw [← mul_assoc (relativeScale a b), relativeScale_mul]
    ring
  rw [hQ, hP] at hLocal
  have hInside : relativeSimilarity a b '' (horizontalRoot (mixedGraft B q) ∩
      ball (prefixChart q b x) (L*(prefixScale q b*r))) =
      horizontalRoot (mixedGraft B p) ∩
      ball (relativeSimilarity a b (prefixChart q b x)) (L*(relativeScale a b*(prefixScale q b*r))) := by
    simpa only [relativeSimilarity_prefixChart] using hLocal
  have h := hCompare (actual_open B p) (actual_open B q)
    (actual_mixed_outwardPhaseModels B p) (actual_mixed_outwardPhaseModels B q)
    (prefixChart q b x) hxQ (prefixScale q b*r) (mul_pos (prefixScale_pos q b) hr)
    (relativeTranslation a b) (relativeScale_pos a b) (relativeFrame a b) hInside
  change ABG5.MeasurePowerBound
    (ABG5.normalizeOn (planarEntranceMeasure (actual_open B p))
      ((horizontalRoot (mixedGraft B p))ᶜ ∩ ball (relativeSimilarity a b (prefixChart q b x))
        (relativeScale a b*(prefixScale q b*r)/2)))
    ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
    ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
      (ABG5.normalizeOn (planarEntranceMeasure (actual_open B p))
        ((horizontalRoot (mixedGraft B p))ᶜ ∩ ball (relativeSimilarity a b (prefixChart q b x))
          (relativeScale a b*(prefixScale q b*r)/2))) C θ at h
  simpa only [actualPatchLaw, relativeSimilarity_prefixChart, ← mul_assoc (relativeScale a b),
    relativeScale_mul] using h

/-- A finite match of the two schedules gives the actual comparison on a
retained ball whenever all deeper caps in either suffix avoid that ball. -/
theorem actual_power_of_retained_finite_match :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t) {p q : ℝ}
        (a : Address t p) (b : Address t q) (x : Ambient 3) (s : ℝ) (N : ℕ), 0 < s →
        RetainedProjection x s → x ∈ frontier (suffixRoot B q b.val.length) →
        (∀ k ≤ N, highLabel p (a.val.length+k) ↔ highLabel q (b.val.length+k)) →
        let r := retainedRadius s L
        (∀ w : (suffixRules (roundedNodeHeight t) p a.val.length).Address, N < w.val.length →
          Disjoint (ball x (L*r)) (addressCap B p a.val.length w.val)) →
        (∀ w : (suffixRules (roundedNodeHeight t) q b.val.length).Address, N < w.val.length →
          Disjoint (ball x (L*r)) (addressCap B q b.val.length w.val)) →
        ABG5.MeasurePowerBound (actualPatchLaw B a x r)
          ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
        ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
          (actualPatchLaw B a x r) C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ := actual_power_on_common_suffix
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro t B p q a b x s N hs hret hx hmatch r htailP htailQ
  obtain ⟨hr, hb⟩ := retainedProjection_ball hs (zero_lt_one.trans hL).le hret
  exact hCompare B a b x r hr hb hx (suffixRoot_inter_eq_of_finite_match B hmatch htailP htailQ)

/-- In the homogeneous high schedule every phase matches, so every
retained window compares with no deeper-cap avoidance hypothesis. -/
theorem actual_high_power_on_retained_windows :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (a b : Address t 1)
        (x : Ambient 3) (s : ℝ), 0 < s → RetainedProjection x s →
        x ∈ frontier (suffixRoot B 1 b.val.length) →
        let r := retainedRadius s L
        ABG5.MeasurePowerBound (actualPatchLaw B a x r)
          ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
        ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
          (actualPatchLaw B a x r) C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ := actual_power_on_common_suffix
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro t B a b x s hs hret hx r
  obtain ⟨hr, hb⟩ := retainedProjection_ball hs (zero_lt_one.trans hL).le hret
  have hmatch : suffixRoot B 1 a.val.length = suffixRoot B 1 b.val.length :=
    suffixRoot_eq_of_match B (fun k => ⟨fun _ => highLabel_one _, fun _ => highLabel_one _⟩)
  exact hCompare B a b x r hr hb hx (congrArg (· ∩ ball x (L*r)) hmatch)

/-- Every genuine shifted root has a retained boundary point over the
center of the horizontal footprint. -/
theorem exists_retained_suffix_frontier (B : GeneratorBounds t) (p : ℝ) (n : ℕ) :
    ∃ x ∈ frontier (suffixRoot B p n), RetainedProjection x (1/2) := by
  let U := suffixRoot B p n
  let e : Ambient 3 := WithLp.toLp 2 ![0, 0, 1]
  let f : ℝ → Ambient 3 := fun u => u • e
  have hf : Continuous f := continuous_id.smul continuous_const
  have he : e.ofLp 2 = 1 := rfl
  have h₁ (u : ℝ) : (f u).ofLp 2 = u := by
    simp [f, smul_eq_mul, he]
  have h₀ (u : ℝ) (i : Fin 2) : (f u).ofLp i.castSucc = 0 := by
    have hi : e.ofLp i.castSucc = 0 := by fin_cases i <;> rfl
    simp [f, smul_eq_mul, hi]
  let H := f ⁻¹' U
  have hne : H.Nonempty := ⟨1, Or.inl (show 0 < (f 1).ofLp 2 by rw [h₁]; norm_num)⟩
  have hBd : BddBelow H := by
    refine ⟨-(1/10:ℝ), ?_⟩
    intro u hu
    change f u ∈ U at hu
    rcases hu with hu | hu
    · have h : 0 < (f u).ofLp 2 := hu
      rw [h₁] at h
      linarith
    · have hp := suffixGraft_subset_pyramid B p n hu (0 : Fin 2)
      change |(f u).ofLp 2| < (1/5:ℝ)*(1/2-|(f u).ofLp (0 : Fin 2).castSucc|) at hp
      rw [h₁, h₀, abs_zero, sub_zero] at hp
      linarith only [(abs_lt.mp hp).1]
  let u := sInf H
  have hcut : Iio u ⊆ Hᶜ := fun v hv hV => (not_lt_of_ge (csInf_le hBd hV)) hv
  have hφ : f u ∈ closure U := by
    apply closure_mono (show f '' H ⊆ U from fun _ ⟨v, hv, heq⟩ => heq ▸ hv)
    exact mem_closure_image hf.continuousAt (csInf_mem_closure hne hBd)
  have hψ : f u ∈ closure Uᶜ := by
    have hu : u ∈ closure (Iio u) := by simp
    have hsub : f '' Iio u ⊆ Uᶜ := by
      rintro _ ⟨v, hv, rfl⟩
      exact hcut hv
    exact closure_mono hsub (mem_closure_image hf.continuousAt hu)
  have hx : f u ∈ frontier U := by rw [frontier_eq_closure_inter_closure]; exact ⟨hφ, hψ⟩
  have hfoot : f u ∈ openFootprintWindow := by
    intro i
    change |(f u).ofLp i.castSucc| < (1/2:ℝ)
    rw [h₀]
    norm_num
  exact ⟨f u, hx, fun i => ⟨by rw [h₀]; norm_num,
    suffix_frontier_thin_projection B p n hx hfoot i⟩⟩

/-- A root address and a distinct first-generation address give an actual
homogeneous pair at an interior boundary point of the suffix footprint. -/
theorem actual_high_root_child_comparison :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t),
        ∃ (a b : Address t 1) (x : Ambient 3),
          a.val.length = 1 ∧ b.val.length = 0 ∧ RetainedProjection x (1/2) ∧
          x ∈ frontier (suffixRoot B 1 b.val.length) ∧
          let r := retainedRadius (1/2) L
          ABG5.MeasurePowerBound (actualPatchLaw B a x r)
            ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
          ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
            (actualPatchLaw B a x r) C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ := actual_high_power_on_retained_windows
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro t B
  let R := rules (roundedNodeHeight t) 1
  let b : Address t 1 := R.root
  obtain ⟨label, hlabel⟩ := R.noTerminal b.val b.property
  let a : Address t 1 := R.extend b hlabel
  obtain ⟨x, hx, hxRet⟩ := exists_retained_suffix_frontier B 1 b.val.length
  exact ⟨a, b, x, rfl, rfl, hxRet, hx, hCompare B a b x (1/2) (by norm_num) hxRet hx⟩

/-- The half-frequency schedule has a low root and a high first
generation. Two distinct children of a common depth-one site therefore
give compatible actual mixed suffix windows. -/
theorem actual_half_sibling_comparison :
    ¬ highLabel (1/2) 0 ∧ highLabel (1/2) 1 ∧
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t),
        ∃ (a b : Address t (1/2)) (x : Ambient 3),
          a ≠ b ∧ a.val.length = 2 ∧ b.val.length = 2 ∧ RetainedProjection x (1/2) ∧
          x ∈ frontier (suffixRoot B (1/2) b.val.length) ∧
          let r := retainedRadius (1/2) L
          ABG5.MeasurePowerBound (actualPatchLaw B a x r)
            ((actualPatchLaw B b x r).map (relativeSimilarity a b)) C θ ∧
          ABG5.MeasurePowerBound ((actualPatchLaw B b x r).map (relativeSimilarity a b))
            (actualPatchLaw B a x r) C θ := by
  have h₀ : ¬ highLabel (1/2) 0 := by
    norm_num [highLabel, switchAt, quota, show Nat.sqrt 0 = 0 by decide]
  have h₁ : highLabel (1/2) 1 := by
    norm_num [highLabel, switchAt, quota, show Nat.sqrt 1 = 1 by decide]
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ := actual_power_on_common_suffix
  refine ⟨h₀, h₁, L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro t B
  let h := roundedNodeHeight t
  let R := rules h (1/2)
  obtain ⟨label, hlabel⟩ := R.noTerminal R.root.val R.root.property
  let parent : R.Address := R.extend R.root hlabel
  let i : FacetIndex := .inr (0, false)
  let j : FacetIndex := .inr (0, true)
  obtain ⟨u, hu⟩ := OrientedFacetWindows.catalog_nonempty h i
  obtain ⟨v, hv⟩ := OrientedFacetWindows.catalog_nonempty h j
  obtain ⟨la, hla⟩ := mark_exists h (m := .inr (i, u)) hu
  obtain ⟨lb, hlb⟩ := mark_exists h (m := .inr (j, v)) hv
  have hab : la ≠ lb := by
    intro he
    have hm := hla.symm.trans (he ▸ hlb)
    have hFacet := congrArg Prod.fst (Sum.inr.inj hm)
    exact Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj hFacet))
  have ha : R.allowed parent.val la := by
    change (mark h la).high ↔ highLabel (1/2) 1
    rw [hla]
    exact ⟨fun _ => h₁, fun _ => trivial⟩
  have hb : R.allowed parent.val lb := by
    change (mark h lb).high ↔ highLabel (1/2) 1
    rw [hlb]
    exact ⟨fun _ => h₁, fun _ => trivial⟩
  let a : Address t (1/2) := R.extend parent ha
  let b : Address t (1/2) := R.extend parent hb
  have hne : a ≠ b := by
    intro he
    have hwords := congrArg Subtype.val he
    have hlabels : parent.val ++ [la] = parent.val ++ [lb] := hwords
    exact hab (List.singleton_inj.mp (List.append_cancel_left hlabels))
  obtain ⟨x, hx, hret⟩ := exists_retained_suffix_frontier B (1/2) b.val.length
  obtain ⟨hr, hball⟩ := retainedProjection_ball (by norm_num : (0:ℝ) < 1/2)
    (zero_lt_one.trans hL).le hret
  exact ⟨a, b, x, hne, rfl, rfl, hret, hx, hCompare B a b x _ hr hball hx rfl⟩

end

end ABG4.MixedMatchedReturn
