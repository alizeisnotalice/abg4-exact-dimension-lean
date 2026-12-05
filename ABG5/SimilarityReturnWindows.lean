module

public import ABG5.LocalReturnGeometry
public import Harmonic.ExitSimilarity

/-!
# Planar-flux comparison between similar return windows

The similarity identifies the local Brownian reference exits. Each planar entrance
measure is formed in the original outward coordinates of its own full domain.
-/

open Harmonic MeasureTheory Metric Set

@[expose] public section

namespace ABG5

noncomputable section

/-- A spatial similarity multiplies Euclidean distances by its scale. -/
theorem dist_exitSimilarity {d : ℕ} (a : Ambient d) {s : ℝ} (hs : 0 < s)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x y : Ambient d) :
    dist (exitSimilarity a hs A x) (exitSimilarity a hs A y) = s * dist x y := by
  simp only [exitSimilarity_apply, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, ← A.map_sub,
    norm_smul, Real.norm_of_nonneg hs.le, A.norm_map]

/-- The image of an open ball has the corresponding center and scaled radius. -/
theorem image_ball_exitSimilarity {d : ℕ} (a c : Ambient d) {s : ℝ} (hs : 0 < s)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) (r : ℝ) :
    exitSimilarity a hs A '' ball c r = ball (exitSimilarity a hs A c) (s * r) := by
  ext z
  obtain ⟨x, rfl⟩ := (exitSimilarity a hs A).surjective z
  rw [(exitSimilarity a hs A).injective.mem_set_image, mem_ball, mem_ball,
    dist_exitSimilarity, mul_lt_mul_iff_right₀ hs]

namespace ReturnWindow

variable {n : ℕ}

/-- The inner target is determined by the local window. -/
theorem innerTarget_eq_ball_sdiff_inside (W : ReturnWindow n) (hr : 0 < W.innerRadius) :
    W.innerTarget = ball W.center (W.innerRadius / 2) \ W.inside := by
  have hsub : ball W.center (W.innerRadius / 2) ⊆ ball W.center W.outerRadius :=
    ball_subset_ball (by linarith [W.radius_lt])
  ext z
  constructor
  · rintro ⟨hzD, hzB⟩
    exact ⟨hzB, fun hz => hzD hz.1⟩
  · rintro ⟨hzB, hzD⟩
    exact ⟨fun hz => hzD ⟨hz, hsub hzB⟩, hzB⟩

/-- Similarity agreement on the local window suffices to carry its inner target. -/
theorem image_innerTarget_exitSimilarity (W₁ W₂ : ReturnWindow n)
    (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s) (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    (hr₂ : 0 < W₂.innerRadius)
    (hInside : exitSimilarity a hs A '' W₂.inside = W₁.inside)
    (hCenter : exitSimilarity a hs A W₂.center = W₁.center)
    (hRadius : s * W₂.innerRadius = W₁.innerRadius) :
    exitSimilarity a hs A '' W₂.innerTarget = W₁.innerTarget := by
  have hr₁ : 0 < W₁.innerRadius := hRadius ▸ mul_pos hs hr₂
  rw [W₂.innerTarget_eq_ball_sdiff_inside hr₂, W₁.innerTarget_eq_ball_sdiff_inside hr₁,
    Set.image_sdiff (exitSimilarity a hs A).injective, image_ball_exitSimilarity,
    hCenter, ← mul_div_assoc, hRadius, hInside]

/-- In a smaller open ball the frontier of the local window is the full-domain frontier. -/
theorem frontier_domain_inter_ball_eq (W : ReturnWindow n) {r : ℝ} (hr : r ≤ W.outerRadius) :
    frontier W.domain ∩ ball W.center r = frontier W.inside ∩ ball W.center r := by
  have hInter : W.inside ∩ ball W.center r = W.domain ∩ ball W.center r := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      exact ⟨hz.1, hb⟩
    · rintro ⟨hz, hb⟩
      exact ⟨⟨hz, ball_subset_ball hr hb⟩, hb⟩
  calc
    _ = frontier (W.domain ∩ ball W.center r) ∩ ball W.center r :=
      (frontier_inter_open_inter isOpen_ball).symm
    _ = frontier (W.inside ∩ ball W.center r) ∩ ball W.center r := by rw [hInter]
    _ = _ := frontier_inter_open_inter isOpen_ball

/-- The local frontier transports without requiring the two full domains to be similar. -/
theorem image_frontier_domain_inter_ball_exitSimilarity (W₁ W₂ : ReturnWindow n)
    (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s) (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    (hInside : exitSimilarity a hs A '' W₂.inside = W₁.inside)
    (hCenter : exitSimilarity a hs A W₂.center = W₁.center)
    {r : ℝ} (hr₂ : r ≤ W₂.outerRadius) (hr₁ : s * r ≤ W₁.outerRadius) :
    exitSimilarity a hs A '' (frontier W₂.domain ∩ ball W₂.center r) =
      frontier W₁.domain ∩ ball W₁.center (s * r) := by
  let e := exitSimilarity a hs A
  rw [W₂.frontier_domain_inter_ball_eq hr₂, W₁.frontier_domain_inter_ball_eq hr₁,
    Set.image_inter e.injective, e.image_frontier, hInside, image_ball_exitSimilarity, hCenter]

/-- A corresponding center remains on the frontier of the full domain. -/
theorem center_mem_frontier_exitSimilarity (W₁ W₂ : ReturnWindow n)
    (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s) (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    (hr₂ : 0 < W₂.innerRadius)
    (hInside : exitSimilarity a hs A '' W₂.inside = W₁.inside)
    (hCenter : exitSimilarity a hs A W₂.center = W₁.center)
    (hRadius : s * W₂.innerRadius = W₁.innerRadius)
    (hFrontier : W₂.center ∈ frontier W₂.domain) :
    W₁.center ∈ frontier W₁.domain := by
  have hr₁ : s * W₂.innerRadius ≤ W₁.outerRadius := by
    rw [hRadius]
    exact W₁.radius_lt.le
  have h := W₁.image_frontier_domain_inter_ball_exitSimilarity W₂ a hs A
    hInside hCenter W₂.radius_lt.le hr₁
  have hMem : exitSimilarity a hs A W₂.center ∈
      exitSimilarity a hs A '' (frontier W₂.domain ∩ ball W₂.center W₂.innerRadius) :=
    ⟨W₂.center, ⟨hFrontier, mem_ball_self hr₂⟩, rfl⟩
  rw [h, hCenter] at hMem
  exact hMem.1

/-- Choose a source corkscrew and transport its full clearance ball into the destination
window. Both poles lie at the required inner scale. -/
theorem exists_corkscrew_exitSimilarity {n : ℕ} {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K + 3) * (32 * K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1 / (16 * K ^ 2)) (W₁ W₂ : ReturnWindow n)
    (hShape₂ : OutwardPhaseModels n K M ε W₂.domain)
    (hr₂ : 0 < W₂.innerRadius) (hx₂ : W₂.center ∈ frontier W₂.domain)
    (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s)
    (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    (hCenter : exitSimilarity a hs A W₂.center = W₁.center)
    (hRadius : s * W₂.innerRadius = W₁.innerRadius)
    (hInside : exitSimilarity a hs A '' W₂.inside = W₁.inside) :
    ∃ w₂ ∈ ball W₂.center (W₂.innerRadius / 8),
      ball w₂ ((1 / (4 * K)) * W₂.innerRadius / 8) ⊆ W₂.inside ∧
      exitSimilarity a hs A w₂ ∈ ball W₁.center (W₁.innerRadius / 8) ∧
      ball (exitSimilarity a hs A w₂) ((1 / (4 * K)) * W₁.innerRadius / 8) ⊆ W₁.inside := by
  let e := exitSimilarity a hs A
  let c := 1 / (4 * K)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < c := by positivity
  have hInnerSub : ball W₂.center (W₂.innerRadius / 8) ⊆ ball W₂.center W₂.outerRadius :=
    ball_subset_ball (by linarith [W₂.radius_lt])
  obtain ⟨_, _, _, _, _, _, hGeo⟩ :=
    exists_localized_log_harnackChains_of_bilateral_phase_models (n := n + 1) hK hM hε hεK
  obtain ⟨w₂, _, hBall₂, _⟩ := (hGeo W₂.isOpen_domain hShape₂.localModels).1
    W₂.center hx₂ (W₂.innerRadius / 8) (by positivity)
  change ball w₂ (c * (W₂.innerRadius / 8)) ⊆ _ at hBall₂
  have hw₂ : w₂ ∈ ball W₂.center (W₂.innerRadius / 8) :=
    (hBall₂ (mem_ball_self (by positivity))).2
  have hFoot₂ : ball w₂ (c * W₂.innerRadius / 8) ⊆ W₂.inside := by
    rw [mul_div_assoc]
    exact hBall₂.trans (inter_subset_inter_right _ hInnerSub)
  have hNearMap : e '' ball W₂.center (W₂.innerRadius / 8) =
      ball W₁.center (W₁.innerRadius / 8) := by
    rw [image_ball_exitSimilarity, hCenter, ← mul_div_assoc, hRadius]
  have hFootMap : e '' ball w₂ (c * W₂.innerRadius / 8) =
      ball (e w₂) (c * W₁.innerRadius / 8) := by
    rw [image_ball_exitSimilarity]
    congr 1
    rw [← hRadius]
    ring
  refine ⟨w₂, hw₂, hFoot₂, hNearMap ▸ mem_image_of_mem e hw₂, ?_⟩
  rw [← hFootMap, ← hInside]
  exact image_mono hFoot₂

end ReturnWindow

/-- Uniform two-sided power comparison of the two actual, normalized planar entrance
measures when a similarity identifies the local return windows. -/
theorem uniform_phase_return_power_comparison_similarity (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K + 3) * (32 * K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1 / (16 * K ^ 2)) :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (W₁ W₂ : ReturnWindow n),
        OutwardPhaseModels n K M ε W₁.domain → OutwardPhaseModels n K M ε W₂.domain →
        0 < W₂.innerRadius →
        W₁.outerRadius = L * W₁.innerRadius → W₂.outerRadius = L * W₂.innerRadius →
        W₂.center ∈ frontier W₂.domain →
        ∀ (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s)
          (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)),
          exitSimilarity a hs A W₂.center = W₁.center →
          s * W₂.innerRadius = W₁.innerRadius →
          exitSimilarity a hs A '' W₂.inside = W₁.inside →
          let μ₁ := normalizeOn (planarEntranceMeasure W₁.isOpen_domain) W₁.innerTarget
          let μ₂ := (normalizeOn (planarEntranceMeasure W₂.isOpen_domain) W₂.innerTarget).map
            (exitSimilarity a hs A)
          MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ :=
    uniform_phase_return_power_comparison_map n hK hM hε hεK
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro W₁ W₂ hShape₁ hShape₂ hr₂ hOuter₁ hOuter₂ hx₂ a s hs A hCenter hRadius hInside
  let e := exitSimilarity a hs A
  have hr₁ : 0 < W₁.innerRadius := hRadius ▸ mul_pos hs hr₂
  have hx₁ := ReturnWindow.center_mem_frontier_exitSimilarity W₁ W₂ a hs A hr₂
    hInside hCenter hRadius hx₂
  obtain ⟨w₂, hw₂, hFoot₂, hw₁, hFoot₁⟩ :=
    ReturnWindow.exists_corkscrew_exitSimilarity hK hM hε hεK W₁ W₂ hShape₂ hr₂ hx₂
      a hs A hCenter hRadius hInside
  have hTarget := ReturnWindow.image_innerTarget_exitSimilarity W₁ W₂ a hs A hr₂
    hInside hCenter hRadius
  have hMap := harmonicMeasure_similarity_map_restrict a hs A W₂.isOpen_inside
    W₂.measurableSet_innerTarget w₂
  rw [hInside, hTarget] at hMap
  exact hCompare W₁ W₂ hShape₁ hShape₂ hr₁ hr₂ hOuter₁ hOuter₂ hx₁ hx₂
    (e w₂) hw₁ w₂ hw₂ (hFoot₁.trans W₁.inside_subset) (hFoot₂.trans W₂.inside_subset)
    e.measurable hMap

/-- The comparison for two open domains whose intersections with the prescribed outer
balls correspond under the source-to-destination similarity. -/
theorem uniform_phase_return_power_comparison_similarity_local (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K + 3) * (32 * K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1 / (16 * K ^ 2)) :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {D₁ D₂ : Set (Ambient (n + 1))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂),
        OutwardPhaseModels n K M ε D₁ → OutwardPhaseModels n K M ε D₂ →
        ∀ x ∈ frontier D₂, ∀ r > 0,
          ∀ (a : Ambient (n + 1)) {s : ℝ} (hs : 0 < s)
            (A : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)),
            let e := exitSimilarity a hs A
            e '' (D₂ ∩ ball x (L * r)) = D₁ ∩ ball (e x) (L * (s * r)) →
            let F₁ := D₁ᶜ ∩ ball (e x) (s * r / 2)
            let F₂ := D₂ᶜ ∩ ball x (r / 2)
            let μ₁ := normalizeOn (planarEntranceMeasure hD₁) F₁
            let μ₂ := (normalizeOn (planarEntranceMeasure hD₂) F₂).map e
            MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ :=
    uniform_phase_return_power_comparison_similarity n hK hM hε hεK
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro D₁ D₂ hD₁ hD₂ hShape₁ hShape₂ x hx r hr a s hs A e hInside
  let W₁ : ReturnWindow n :=
    ⟨D₁, hD₁, e x, s * r, L * (s * r), by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hL (mul_pos hs hr)⟩
  let W₂ : ReturnWindow n :=
    ⟨D₂, hD₂, x, r, L * r, by simpa only [one_mul] using mul_lt_mul_of_pos_right hL hr⟩
  exact hCompare W₁ W₂ hShape₁ hShape₂ hr rfl rfl hx a hs A rfl rfl hInside

end

end ABG5
