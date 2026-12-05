module

public import ABG4.PhysicalSerialCoreFloor
public import ABG4.PhysicalMixedFineTiles

@[expose] public section
namespace ABG4.PhysicalFineTileRatio
open Set Filter MeasureTheory Harmonic Metric WidthAgeGeometry PhysicalEdgeStrip PhysicalEdgeFlux
  PhysicalMixedFineTiles PhysicalActualFiniteAge Periodic Rellich ReflectedKernel WidthAgeFlux
open scoped ENNReal ContDiff

noncomputable section

private theorem meshTile_dist_le (k : MeshTileIndex) {x y : Ambient 2}
    (hx : x ∈ meshTile k) (hy : y ∈ meshTile k) : dist x y ≤ 2*(Certificate.tau : ℝ) := by
  let t := (Certificate.tau : ℝ)
  have ht : 0 ≤ t := by norm_num [t,Certificate.tau,Certificate.eps,Certificate.delta]
  have h (i : Fin 2) : |x.ofLp i-y.ofLp i| ≤ t := by
    apply abs_le.mpr
    fin_cases i
    · have x0 : x.ofLp 0 ∈ Ico (meshAxis k.1) (meshAxis k.1+t) := hx.1
      have y0 : y.ofLp 0 ∈ Ico (meshAxis k.1) (meshAxis k.1+t) := hy.1
      change -t ≤ x.ofLp 0-y.ofLp 0 ∧ x.ofLp 0-y.ofLp 0 ≤ t
      exact ⟨by linarith only [x0.1,y0.2],by linarith only [x0.2,y0.1]⟩
    · have x1 : x.ofLp 1 ∈ Ico (meshAxis k.2) (meshAxis k.2+t) := hx.2
      have y1 : y.ofLp 1 ∈ Ico (meshAxis k.2) (meshAxis k.2+t) := hy.2
      change -t ≤ x.ofLp 1-y.ofLp 1 ∧ x.ofLp 1-y.ofLp 1 ≤ t
      exact ⟨by linarith only [x1.1,y1.2],by linarith only [x1.2,y1.1]⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  rw [sq_abs] at h0 h1
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change (x.ofLp 0-y.ofLp 0)^2+(x.ofLp 1-y.ofLp 1)^2 ≤ (2*t)^2
  nlinarith only [h0,h1,sq_nonneg t]

/-- A positive lower bound and additive oscillation on a tile imply the
exact pointwise density ratio required by the fine strip estimate. -/
theorem meshTile_ratio_of_additive_oscillation (k : MeshTileIndex) {f : Ambient 2 → ℝ}
    (hLo : ∀ x ∈ meshTile k, (1/128:ℝ) ≤ f x)
    (hOsc : ∀ x ∈ meshTile k, ∀ y ∈ meshTile k,
      |f x-f y| ≤ (2:ℝ)^23*(Certificate.delta:ℝ)+(2:ℝ)^36*(Certificate.tau:ℝ)) :
    ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ f x ∧ f x ≤ (Certificate.ratio : ℝ)*m := by
  by_cases h : (meshTile k).Nonempty
  · let S := f '' meshTile k
    let m := sInf S
    let e := (2:ℝ)^23*(Certificate.delta:ℝ)+(2:ℝ)^36*(Certificate.tau:ℝ)
    have hLS : (1/128:ℝ) ∈ lowerBounds S := by
      rintro _ ⟨x,hx,rfl⟩
      exact hLo x hx
    have hm : (1/128:ℝ) ≤ m := le_csInf (h.image f) hLS
    have he : 0 ≤ e := by norm_num [e,Certificate.delta,Certificate.tau,Certificate.eps]
    have hR : (Certificate.ratio : ℝ) = 1+128*e := by
      push_cast [Certificate.ratio]
      rfl
    refine ⟨m,(by norm_num : (0:ℝ) ≤ 1/128).trans hm,?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_meshTile k)] with x hx
    refine ⟨csInf_le ⟨1/128,hLS⟩ ⟨x,hx,rfl⟩,?_⟩
    have h1 : f x-e ≤ m := by
      apply le_csInf (h.image f)
      rintro _ ⟨y,hy,rfl⟩
      have hh := (abs_le.mp (hOsc x hx y hy)).2
      change f x-f y ≤ e at hh
      linarith only [hh]
    rw [hR]
    have h2 : e ≤ 128*e*m := calc
      e = (128*e)*(1/128:ℝ) := by ring
      _ ≤ (128*e)*m := mul_le_mul_of_nonneg_left hm (by positivity)
    nlinarith only [h1,h2]
  · rw [not_nonempty_iff_eq_empty.mp h,Measure.restrict_empty]
    exact ⟨0,le_rfl,by simp⟩

set_option maxHeartbeats 2400000 in
/-- The old coefficient has the paper's pointwise and Lipschitz bounds
throughout the projected core of the chart. -/
theorem oriented_old_alpha_core_bounds {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
    let a := r42Alpha U
    (∀ x ∈ projectedCore, (1/16:ℝ) ≤ a x ∧ a x ≤ 128) ∧
    (∀ x ∈ projectedCore, ∀ y ∈ projectedCore, |a x-a y| ≤ (2:ℝ)^24*dist x y) := by
  dsimp only
  let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
  let a := r42Alpha U
  let V := r42Plate ⁻¹' ball (0 : Space) (74/100)
  have hS (x : Ambient 2) (hx : x ∈ projectedCore) : ‖r42Plate x‖ ≤ 355/1000 := by
    rw [r42Plate_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    have hxS : x ∈ square (Certificate.d:ℝ) := by rwa [square_d_eq_projectedCore]
    exact (square_norm_sq (by norm_num [Certificate.d,Certificate.a,Certificate.w]) hxS).trans
      (by norm_num [Certificate.d,Certificate.a,Certificate.w])
  have hBV (x : Ambient 2) (hx : x ∈ projectedCore) : x ∈ V :=
    mem_ball.mpr (by rw [dist_zero_right]; exact (hS x hx).trans_lt (by norm_num))
  have hO : IsOpen V := isOpen_ball.preimage r42Plate.continuous
  have hReg : ContDiffOn ℝ (∞ : ℕ∞ω) U (ball 0 (74/100)) := data.odd_harmonic.2
  have hC (x : Ambient 2) (hx : x ∈ projectedCore) : ContDiffAt ℝ 3 U (r42Plate x) := by
    have hx' : r42Plate x ∈ ball (0 : Space) (74/100) := hBV x hx
    exact ((hReg _ hx').contDiffAt (isOpen_ball.mem_nhds hx')).of_le (by decide)
  have hAt (x : Ambient 2) (hx : x ∈ projectedCore) :
      HasDerivAt (fun t : ℝ => U (r42Plate x+t • r42Normal)) (a x) 0 := by
    have hRay : HasDerivAt (fun t : ℝ => r42Plate x+t • r42Normal) r42Normal 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add (r42Plate x)
    have hF : HasFDerivAt U (fderiv ℝ U (r42Plate x)) (r42Plate x+(0:ℝ) • r42Normal) := by
      simpa only [zero_smul,add_zero] using
        ((hC x hx).differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,a,r42Alpha] using hF.comp_hasDerivAt (0:ℝ) hRay
  obtain ⟨hHi,hLo⟩ := oddHalfBallData_normal_bounds_at_47_100_and_355_1000 r42Normal_norm
    data.continuous data.nonneg data.zero data.smooth data.laplacian data.normalized
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
  · have h0 := hLo (r42Plate x) (hS x hx) (r42Plate_height x)
    have h1 := hHi (r42Plate x) ((hS x hx).trans (by norm_num)) (r42Plate_height x)
    change _ ≤ deriv (fun t : ℝ => U (r42Plate x+t • r42Normal)) 0 at h0
    change deriv (fun t : ℝ => U (r42Plate x+t • r42Normal)) 0 ≤ _ at h1
    rw [(hAt x hx).deriv] at h0 h1
    exact ⟨h0,h1⟩
  · have hAC : ContDiffOn ℝ 1 a V :=
      ((hReg.fderiv_of_isOpen isOpen_ball (m := 1) (by decide)).comp
        r42Plate.contDiff.contDiffOn (fun _ hx => hx)).clm_apply contDiffOn_const
    have hAD (z : Ambient 2) (hz : z ∈ projectedCore) : DifferentiableAt ℝ a z :=
      ((hAC z (hBV z hz)).contDiffAt (hO.mem_nhds (hBV z hz))).differentiableAt (by decide)
    have hBound (z : Ambient 2) (hz : z ∈ projectedCore) : ‖fderiv ℝ a z‖ ≤ (2:ℝ)^24 := by
      apply (r42Alpha_fderiv_norm_le (hC z hz)).trans
      exact (norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 r42Normal_norm
        data.continuous data.nonneg data.zero data.smooth data.laplacian data.normalized
        ((hS z hz).trans (by norm_num)) (by norm_num : 2 ≤ 3)).trans (by norm_num)
    have hConv : Convex ℝ projectedCore :=
      (convex_Icc _ _).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) (𝕜 := ℝ) 0) |>.inter
        ((convex_Icc _ _).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) (𝕜 := ℝ) 1))
    simpa only [Real.norm_eq_abs,dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le hAD hBound hConv hy hx

/-- The projected density quotient has a Lipschitz bound from the norm
and vertical derivative of the same smooth model gradient. -/
theorem model_projected_ratio_difference {q₁ q₂ v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : q₁ ≤ 2*v₁) (h₂ : q₂ ≤ 2*v₂) :
    |q₁^2/v₁-q₂^2/v₂| ≤ 4* |q₁-q₂| +4* |v₁-v₂| := by
  let r₁ := q₁/v₁
  let r₂ := q₂/v₂
  have hr₁ : r₁ ∈ Icc (0:ℝ) 2 := ⟨div_nonneg hq₁ hv₁.le,(div_le_iff₀ hv₁).mpr h₁⟩
  have hr₂ : r₂ ∈ Icc (0:ℝ) 2 := ⟨div_nonneg hq₂ hv₂.le,(div_le_iff₀ hv₂).mpr h₂⟩
  have hEq : q₁^2/v₁-q₂^2/v₂ = (r₁+r₂)*(q₁-q₂)-(r₁*r₂)*(v₁-v₂) := by
    dsimp only [r₁,r₂]
    field_simp [hv₁.ne',hv₂.ne']
    ring
  rw [hEq]
  calc
    _ ≤ |(r₁+r₂)*(q₁-q₂)| + |(r₁*r₂)*(v₁-v₂)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le ((r₁+r₂)*(q₁-q₂)) (-((r₁*r₂)*(v₁-v₂)))
    _ = (r₁+r₂)* |q₁-q₂| +(r₁*r₂)* |v₁-v₂| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (add_nonneg hr₁.1 hr₂.1),abs_of_nonneg (mul_nonneg hr₁.1 hr₂.1)]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (show r₁+r₂ ≤ 4 by linarith only [hr₁.2,hr₂.2]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right
        (show r₁*r₂ ≤ 4 from (mul_le_mul hr₁.2 hr₂.2 hr₂.1 (by norm_num)).trans_eq (by norm_num))
        (abs_nonneg _))

/-- The component bounds of the paper imply the full density ratio on an
actual complete fine tile. The factor two uses the physical tile diameter. -/
theorem actualFineTile_ratio_of_component_bounds {α v : Ambient 2 → ℝ}
    (k : MeshTileIndex) (hk : k ∈ actualFineTiles)
    (ha : ∀ x ∈ projectedCore, (1/16:ℝ) ≤ α x ∧ α x ≤ 128)
    (hv : ∀ x ∈ projectedCore, (1/8:ℝ) ≤ v x ∧ v x ≤ 800)
    (haLip : ∀ x ∈ projectedCore, ∀ y ∈ projectedCore,
      |α x-α y| ≤ (2:ℝ)^24*dist x y)
    (hvLip : ∀ x ∈ projectedCore, ∀ y ∈ projectedCore,
      |v x-v y| ≤ ((2:ℝ)^15/(Certificate.eps:ℝ))*dist x y) :
    ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ α x*v x ∧ α x*v x ≤ (Certificate.ratio : ℝ)*m := by
  have hSub : meshTile k ⊆ projectedCore := fun x hx =>
    fineTiles_subset_projectedCore (mem_iUnion₂.mpr ⟨k,hk,hx⟩)
  apply meshTile_ratio_of_additive_oscillation k
  · intro x hx
    calc
      (1/128:ℝ) = (1/16)*(1/8) := by norm_num
      _ ≤ _ := mul_le_mul (ha x (hSub hx)).1 (hv x (hSub hx)).1 (by norm_num)
        ((by norm_num : (0:ℝ) ≤ 1/16).trans (ha x (hSub hx)).1)
  · intro x hx y hy
    obtain ⟨hαn,hαu⟩ := ha x (hSub hx)
    obtain ⟨hvn,hvu⟩ := hv y (hSub hy)
    have hα0 : 0 ≤ α x := (by norm_num : (0:ℝ) ≤ 1/16).trans hαn
    have hv0 : 0 ≤ v y := (by norm_num : (0:ℝ) ≤ 1/8).trans hvn
    have he : 0 < (Certificate.eps:ℝ) := by norm_num [Certificate.eps]
    have hDist := meshTile_dist_le k hx hy
    have hA := (haLip x (hSub hx) y (hSub hy)).trans
      (mul_le_mul_of_nonneg_left hDist (by norm_num : (0:ℝ) ≤ 2^24))
    have hV := (hvLip x (hSub hx) y (hSub hy)).trans
      (mul_le_mul_of_nonneg_left hDist (div_nonneg (by norm_num) he.le))
    calc
      _ = |α x*(v x-v y)+(α x-α y)*v y| := by congr 1; ring
      _ ≤ α x* |v x-v y| +|α x-α y| *v y := by
        simpa only [abs_mul,abs_of_nonneg hα0,abs_of_nonneg hv0] using
          abs_add_le (α x*(v x-v y)) ((α x-α y)*v y)
      _ ≤ 128*(((2:ℝ)^15/(Certificate.eps:ℝ))*(2*(Certificate.tau:ℝ)))+
          ((2:ℝ)^24*(2*(Certificate.tau:ℝ)))*800 :=
        add_le_add (mul_le_mul hαu hV (abs_nonneg _) (by norm_num))
          (mul_le_mul hA hvu hv0 (by norm_num [Certificate.tau,Certificate.eps,Certificate.delta]))
      _ ≤ _ := by norm_num [Certificate.eps,Certificate.tau,Certificate.delta]

/-- For the actual normalized flat profile the remaining tile oscillation
input reduces to the bounds on the unweighted projected model. -/
theorem actualFineTiles_ratio_of_projected_model {u : Space → ℝ} (data : R42FlatOldSiteData u)
    {v : Ambient 2 → ℝ}
    (hV : ∀ x ∈ projectedCore, (1/8:ℝ) ≤ v x ∧ v x ≤ 800)
    (hLip : ∀ x ∈ projectedCore, ∀ y ∈ projectedCore,
      |v x-v y| ≤ ((2:ℝ)^15/(Certificate.eps:ℝ))*dist x y) :
    let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
    ∀ k ∈ actualFineTiles, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ r42Alpha U x*v x ∧ r42Alpha U x*v x ≤ (Certificate.ratio : ℝ)*m := by
  dsimp only
  intro k hk
  obtain ⟨ha,haLip⟩ := oriented_old_alpha_core_bounds data
  exact actualFineTile_ratio_of_component_bounds k hk ha hV haLip hLip

end

end ABG4.PhysicalFineTileRatio
