module

public import ABG4.PhysicalWindowCore
public import ABG4.WhitneyWidthGeometry

@[expose] public section

namespace ABG4

open Filter Harmonic MeasureTheory Metric OrganizedSites PhysicalStage Set SixFaces
open scoped ENNReal Topology

private theorem entryTube_open (E : Set (Ambient 3)) (u : ℝ) :
    IsOpen (entryTube E u) :=
  isOpen_lt (continuous_infDist_pt E) continuous_const

private theorem ambientLine_codim (v : Ambient 3) :
    2 ≤ Module.finrank ℝ (ℝ ∙ v : Submodule ℝ (Ambient 3))ᗮ := by
  have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h
  by_cases hv : v = 0
  · subst v
    rw [Submodule.span_zero_singleton, Submodule.bot_orthogonal_eq_top, finrank_top, finrank_euclideanSpace_fin]
    decide
  · rw [finrank_span_singleton hv] at h
    omega

/-- Core mass and two-sided corkscrews control a finite union of physical
edge tubes under the normalized, true aperture law. The constants are
uniform in the parent scale, the aperture, and all edge locations. -/
theorem normalized_finite_edge_tube_decay {I : Type*} [Fintype I]
    {D : Set (Ambient 3)} {μ : Measure (Ambient 3)}
    (hfin : ∀ x : Ambient 3, ∀ r : ℝ, μ (ball x r) ≠ ∞)
    (hsupp : μ (frontier D)ᶜ = 0) {a B : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 1 ≤ B)
    (hcork : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y : Ambient 3,
      ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4))
    (hdoub : ∀ z ∈ frontier D, ∀ r > 0,
      μ (ball z (2*r)) ≤ ENNReal.ofReal B * μ (ball z r)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (F : Set (Ambient 3)) (x : Ambient 3)
      (w : ℝ), x ∈ frontier D → 0 < w →
      ball x (w/80) ⊆ F → F ⊆ ball x (3*w) → 0 < μ F →
      ∀ (o v : I → Ambient 3) (u : ℝ), 0 < u → u < 1 →
      (normalizeOn μ F).real
          (⋃ i, entryTube {z | z-o i ∈ (ℝ ∙ v i : Submodule ℝ (Ambient 3))} (u*(3*w))) ≤
        C * u^γ := by
  obtain ⟨C₀,γ,hC₀,hγ,hTube⟩ := affine_edge_tube_decay hfin hsupp ha ha₁
    (zero_lt_one.trans_le hB) hcork hdoub
  let T := B * (560:ℝ) ^ (Real.log B / Real.log 2)
  have hT : 0 < T := mul_pos (zero_lt_one.trans_le hB) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Fintype.card I * C₀ * T, γ, by positivity, hγ, ?_⟩
  intro F x w hx hw hinner houter hFpos o v u hu hu₁
  let R := 3*w
  let F' := ball x (2*R)
  let U (i : I) := entryTube {z | z-o i ∈ (ℝ ∙ v i : Submodule ℝ (Ambient 3))} (u*R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSmall : ball x (w/80) ⊆ F' :=
    ball_subset_ball (by dsimp [F',R]; linarith)
  have hBig : F' ⊆ ball x (560*(w/80)) :=
    ball_subset_ball (by dsimp [F',R]; linarith)
  have hFsub : F ⊆ F' := houter.trans (ball_subset_ball (by dsimp [R]; linarith))
  have hPF' : 0 < μ F' := hFpos.trans_le (measure_mono hFsub)
  have hFfin : μ F ≠ ∞ := measure_ne_top_of_subset hFsub (hfin _ _)
  have hFreal : 0 < μ.real F := ENNReal.toReal_pos hFpos.ne' hFfin
  have hF'real : 0 < μ.real F' := ENNReal.toReal_pos hPF'.ne' (hfin _ _)
  have hin' : μ (ball x (1*(w/80)) ∩ F') = μ (ball x (1*(w/80))) := by
    simpa only [one_mul] using congrArg μ (inter_eq_left.mpr hSmall)
  have hLower := localBallMassFraction_lower_bound hBig hPF' (hfin _ _) hin' (hdoub x hx)
    (by norm_num : (1:ℝ) ≤ 560) hB zero_lt_one le_rfl (by positivity : 0 < w/80)
  simp only [one_mul, Real.one_rpow, mul_one] at hLower
  change T⁻¹ ≤ μ.real (ball x (w/80)) / μ.real F' at hLower
  have hMass : μ.real F' ≤ T * μ.real F := by
    have h₁ := (le_div_iff₀ hF'real).mp hLower
    have h₂ := measureReal_mono hinner hFfin
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hT.le
    rwa [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at h₃
  have hU : MeasurableSet (⋃ i, U i) :=
    (isOpen_iUnion (fun i => entryTube_open _ _)).measurableSet
  rw [normalizeOn_real μ F hU]
  apply (div_le_iff₀ hFreal).mpr
  calc
    μ.real ((⋃ i, U i) ∩ F) ≤ μ.real (⋃ i, U i ∩ ball x R) := by
      apply measureReal_mono
      · rintro z ⟨hz,hzF⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨i,hi,houter hzF⟩
      · apply measure_ne_top_of_subset _ (hfin x R)
        intro z hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact hi.2
    _ ≤ ∑ i, μ.real (U i ∩ ball x R) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, C₀ * u^γ * μ.real F' := by
      apply Finset.sum_le_sum
      intro i _
      exact hTube _ (ambientLine_codim (v i)) (o i) x R hR u hu hu₁
    _ = Fintype.card I * (C₀*u^γ*μ.real F') := by simp
    _ ≤ Fintype.card I * (C₀*u^γ*(T*μ.real F)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hMass (mul_nonneg hC₀.le (Real.rpow_nonneg hu.le _)))
        (Nat.cast_nonneg _)
    _ = _ := by ring

local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSpace R.Address := ⊤
local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSingletonClass R.Address :=
  ⟨fun _ => trivial⟩
local instance {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance {count : ℕ → ℕ} : MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

set_option maxHeartbeats 800000 in
/-- Quantitative localization of thin children near finitely many facet
edges implies the exponential width tail for the actual conditional word
laws, with constants independent of the observed physical prefix. -/
theorem physical_child_width_exponential_tail {I : Type*} [Fintype I]
    {count : ℕ → ℕ} {R : Rules count} {L : Layout R} {p : ℝ} {positive : CapProfile}
    (G : L.Geometry p positive) (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 1 ≤ B)
    (hfin : ∀ x : Ambient 3, ∀ r : ℝ, planarEntranceMeasure hU (ball x r) ≠ ∞)
    (hball : ∀ x ∈ frontier (horizontalRoot V), ∀ r > 0, 0 < planarEntranceMeasure hU (ball x r))
    (hcork : ∀ z ∈ frontier (horizontalRoot V), ∀ r > 0, ∃ x y : Ambient 3,
      ball x (a*r) ⊆ horizontalRoot V ∩ ball z (r/4) ∧
        ball y (a*r) ⊆ (horizontalRoot V)ᶜ ∩ ball z (r/4))
    (hdoub : ∀ z ∈ frontier (horizontalRoot V), ∀ r > 0,
      planarEntranceMeasure hU (ball z (2*r)) ≤ ENNReal.ofReal B * planarEntranceMeasure hU (ball z r))
    (hcore : ∀ a : R.Address, ∃ x ∈ frontier (horizontalRoot V),
      ball x (octadicScale (level a.val)/80) ⊆ L.window a)
    (o v : R.Address → I → Ambient 3)
    (hNear : ∀ (a b : R.Address) (l : Label count), b.val = a.val ++ [l] → 1 ≤ l.1 →
      ∀ z ∈ L.window b, ∃ i,
        infDist z {y | y-o a i ∈ (ℝ ∙ v a i : Submodule ℝ (Ambient 3))} <
          161 * octadicScale (level b.val)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ n a,
      physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0 →
      ∀ t > 0, (A.wordLaw (physicalRootProbability V) n 1 a) {w |
        t < PhysicalAddressCode.wordWidth 1 w} ≤ ENNReal.ofReal (C * Real.exp (-γ*t)) := by
  let μ := physicalRootProbability V
  let flux := planarEntranceMeasure hU
  have hsupp : flux (frontier (horizontalRoot V))ᶜ = 0 :=
    outward_planarEntranceMeasure_frontier_compl hU
      (by exact fun _ h => Or.inl h) (horizontalRoot_bounded_below hV)
  obtain ⟨C₀,γ,hC₀,hγ,hdecay⟩ := normalized_finite_edge_tube_decay (I := I)
    hfin hsupp ha ha₁ hB hcork hdoub
  let C := (1+C₀) * (161:ℝ)^γ
  refine ⟨C,γ,by positivity,hγ,?_⟩
  intro n a hp t ht
  let P := A.wordLaw μ n 1 a
  let S : Set (Word count) := {w | t < PhysicalAddressCode.wordWidth 1 w}
  let P₀ := normalizedPrefixMeasure μ (A.atDepth n) a
  let _ : IsProbabilityMeasure μ := physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos hV hU).ne'
  have hP : IsProbabilityMeasure P := A.wordLaw_isProbabilityMeasure hp
  have hP₀ : IsProbabilityMeasure P₀ := normalizedPrefixMeasure_isProbabilityMeasure hp
  change P S ≤ ENNReal.ofReal (C * Real.exp (-γ*t))
  rw [← ENNReal.ofReal_toReal (measure_ne_top P S)]
  apply ENNReal.ofReal_le_ofReal
  by_cases htLarge : Real.log 161 < t
  · let u := 161 * Real.exp (-t)
    have hu : 0 < u := by dsimp [u]; positivity
    have hu₁ : u < 1 := by
      dsimp [u]
      rw [← Real.exp_log (by norm_num : (0:ℝ) < 161), ← Real.exp_add,Real.exp_lt_one_iff]
      linarith only [htLarge]
    obtain ⟨x,hx,hSmall⟩ := hcore a
    let w := octadicScale (level a.val)
    have hw : 0 < w := octadicScale_pos _
    have hxF : x ∈ L.window a := hSmall (mem_ball_self (by positivity))
    have hOuter : L.window a ⊆ ball x (3*w) := by
      intro z hz
      have hd := physical_dist_le_of_mem_siteWindow _ hz hxF
      rw [(L.site_metrics a).1] at hd
      exact mem_ball.mpr (hd.trans_lt (by change 2*w < 3*w; linarith))
    let E := ⋃ i, entryTube {y | y-o a i ∈ (ℝ ∙ v a i : Submodule ℝ (Ambient 3))} (u*(3*w))
    have hEq : P₀ = normalizeOn flux (L.window a) := by
      change normalizedPrefixMeasure (physicalRootProbability V) (A.atDepth n) a = _
      rw [normalized_physicalPrefix_eq_planar G A hV hU hcovered hp,physicalPrefixAperture_eq_window G a]
    have hA : ∀ᵐ z ∂P₀, A.atDepth n z = a :=
      Measure.ae_smul_measure
        (ae_restrict_mem ((A.measurable n) (measurableSet_singleton a))) _
    have hW : ∀ᵐ z ∂P₀, ∀ m, z ∈ L.window (A.atDepth m z) :=
      Measure.ae_smul_measure (ae_restrict_of_ae hcovered) _
    have hSub : ∀ᵐ z ∂P₀, z ∈ A.word n 1 ⁻¹' S → z ∈ E := by
      filter_upwards [hA,hW] with z hz hwin hbad
      obtain ⟨l,hl⟩ := List.length_eq_one_iff.mp (A.word_length n 1 z)
      have hbad' : t < (l.1+1:ℝ) * Real.log 8 := by
        simpa [S,hl,PhysicalAddressCode.wordWidth, level_singleton, Nat.cast_add] using hbad
      have hl₁ : 1 ≤ l.1 := by
        by_contra h
        have he : l.1 = 0 := by omega
        rw [he] at hbad'
        norm_num at hbad'
        have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 161)
        linarith only [hbad',hlog,htLarge]
      let b := A.atDepth (n+1) z
      have hb : b.val = a.val ++ [l] := by
        dsimp [b]
        rw [← A.append_word n 1 z,hz,hl]
      obtain ⟨i,hi⟩ := hNear a b l hb hl₁ z (hwin (n+1))
      apply mem_iUnion.mpr
      refine ⟨i,hi.trans_le ?_⟩
      have hWidth : octadicScale (level b.val) = w * octadicScale (l.1+1) := by
        rw [hb,level_append,level_singleton,octadicScale_add]
      have hExp : octadicScale (l.1+1) < Real.exp (-t) := by
        rw [show octadicScale (l.1+1) = Real.exp (-(((l.1+1:ℕ) : ℝ)*Real.log 8)) by
          rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 8)]
          rfl]
        exact Real.exp_lt_exp.mpr (by push_cast; linarith only [hbad'])
      rw [hWidth]
      calc
        161*(w * octadicScale (l.1+1)) ≤ 161*(w * Real.exp (-t)) := by gcongr
        _ ≤ u*(3*w) := by dsimp [u]; nlinarith only [mul_pos hw (Real.exp_pos (-t))]
    have hMeas : MeasurableSet S := trivial
    have hPmon : P.real S ≤ P₀.real E := by
      rw [show P = P₀.map (A.word n 1) from rfl,map_measureReal_apply (A.measurable_word n 1) hMeas]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    rw [hEq] at hPmon
    have hFluxPos : 0 < flux (L.window a) :=
      (hball x hx _ (by positivity : 0 < w/80)).trans_le (measure_mono hSmall)
    have hdec := hdecay (L.window a) x w hx hw hSmall hOuter hFluxPos (o a) (v a) u hu hu₁
    have hExpId : u^γ = (161:ℝ)^γ * Real.exp (-γ*t) := by
      dsimp [u]
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,← Real.exp_mul]
      congr 2
      ring
    calc
      _ ≤ C₀*u^γ := hPmon.trans hdec
      _ ≤ C * Real.exp (-γ*t) := by
        rw [hExpId]
        dsimp [C]
        nlinarith only [mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 161) γ)
          (Real.exp_pos (-γ*t))]
  · have hlog : t ≤ Real.log 161 := le_of_not_gt htLarge
    have hExp : 1 ≤ (161:ℝ)^γ * Real.exp (-γ*t) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 161),← Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hlog)]
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ C * Real.exp (-γ*t) := by
        rw [show C * Real.exp (-γ*t) = (1+C₀)*((161:ℝ)^γ * Real.exp (-γ*t)) by dsimp [C]; ring]
        exact one_le_mul_of_one_le_of_one_le (by linarith only [hC₀]) hExp

end ABG4
