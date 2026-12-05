module

public import ABG4.TaperedGenerator
public import ABG4.RellichGraphFlatten
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ABG4.Rellich

open ABG4.PhysicalStage ABG4.RoundedGenerator Filter Harmonic Set
open scoped NNReal Topology

/-- A common Lipschitz bound on the affine pieces gives the global bound, including at seams.
The cells may have arbitrary closed shapes. -/
theorem capProfile_lipschitzWith_of_affine (P : CapProfile) {L : ℝ≥0}
    (hL : ∀ i x y, |P.affineHeight i x - P.affineHeight i y| ≤ (L : ℝ) * dist x y) :
    LipschitzWith L P.height := by
  have hloc (x : Ambient 2) : ∀ᶠ z in 𝓝 x, |P.height z - P.height x| ≤ (L : ℝ) * dist z x := by
    have hc : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ P.cell i → x ∈ P.cell i := by
      apply eventually_all.mpr
      intro i
      by_cases hi : x ∈ P.cell i
      · exact Eventually.of_forall fun _ _ ↦ hi
      · have hn : ∀ᶠ z in 𝓝 x, z ∉ P.cell i := (P.closedCell i).isOpen_compl.mem_nhds hi
        exact hn.mono fun _ hz hzi ↦ (hz hzi).elim
    filter_upwards [hc] with z hz
    obtain ⟨i, hi⟩ := P.exists_cell z
    rw [P.height_eq hi, P.height_eq (hz i hi)]
    exact hL i z x
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let path (t : ℝ) := y + t • (x - y)
  let f (t : ℝ) := |P.height (path t) - P.height y|
  let C : ℝ := (L : ℝ) * dist x y
  have hpath : Continuous path := by dsimp [path]; fun_prop
  have hf : Continuous f := (((P.continuous_height.comp hpath).sub continuous_const).abs)
  have hd (t z : ℝ) : dist (path z) (path t) = |z - t| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(y + z • (x - y)) - (y + t • (x - y))‖ = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hbound (t : ℝ) (_ht : t ∈ Ico (0 : ℝ) 1) (r : ℝ) (hr : C < r) :
      ∃ᶠ z in 𝓝[>] t, slope f t z < r := by
    have hn : ∀ᶠ z in 𝓝 t, |P.height (path z) - P.height (path t)| ≤
        (L : ℝ) * dist (path z) (path t) :=
      (hpath.tendsto t).eventually (hloc (path t))
    have hnear : ∀ᶠ z in 𝓝[>] t, |P.height (path z) - P.height (path t)| ≤
        (L : ℝ) * dist (path z) (path t) := hn.filter_mono nhdsWithin_le_nhds
    have hright : ∀ᶠ z in 𝓝[>] t, t < z := self_mem_nhdsWithin
    apply Eventually.frequently
    filter_upwards [hnear, hright] with z hz hzt
    rw [slope_def_field]
    apply (div_lt_iff₀ (sub_pos.mpr hzt)).2
    have hag : f z - f t ≤ |P.height (path z) - P.height (path t)| := by
      simpa only [f, sub_sub_sub_cancel_right] using
        abs_sub_abs_le_abs_sub (P.height (path z) - P.height y) (P.height (path t) - P.height y)
    rw [hd, abs_of_pos (sub_pos.mpr hzt)] at hz
    have hmul := mul_lt_mul_of_pos_right hr (sub_pos.mpr hzt)
    apply (hag.trans hz).trans_lt
    convert hmul using 1; dsimp [C]; ring
  have hzero : f 0 ≤ C * 0 := by simp [f, path]
  have hder (t : ℝ) (_ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ C * s) C (Ici t) t := by
    simpa using ((hasDerivAt_id t).const_mul C).hasDerivWithinAt
  have hf1 := image_le_of_liminf_slope_right_le_deriv_boundary hf.continuousOn hzero
    (continuous_const.mul continuous_id).continuousOn hder hbound (x := 1) (by norm_num)
  rw [Real.dist_eq]
  simpa [f, path, C, add_comm y] using hf1

/-- The two directed rises around both triangles in each rounded mesh square. -/
structure RoundedRiseBudget (h : NodeIndex → ℝ) : Prop where
  lower : ∀ i j : Fin meshSize,
    (h (i.succ, j.castSucc) - h (i.castSucc, j.castSucc)) ^ 2 +
      (h (i.succ, j.succ) - h (i.succ, j.castSucc)) ^ 2 ≤ (ABG4.Certificate.tau : ℝ) ^ 2
  upper : ∀ i j : Fin meshSize,
    (h (i.succ, j.succ) - h (i.castSucc, j.succ)) ^ 2 +
      (h (i.castSucc, j.succ) - h (i.castSucc, j.castSucc)) ^ 2 ≤ (ABG4.Certificate.tau : ℝ) ^ 2

/-- The rounded graph has Euclidean Lipschitz constant at most one when its directed
edge pairs obey the squared slope budgets. The outer ring and exterior are flat. -/
theorem roundedProfile_lipschitz_one_of_rise_budget (tapered : Ambient 2 → ℝ)
    (hn : ∀ x, tapered x ≤ 0) (hz : TaperedSupport tapered)
    (h : RoundedRiseBudget (roundedNodeHeight tapered)) :
    LipschitzWith 1 (roundedProfile tapered hn hz).height := by
  apply capProfile_lipschitzWith_of_affine
  intro k x y
  change |profileAffineHeight (roundedNodeHeight tapered) (profileIndex.symm k) x -
    profileAffineHeight (roundedNodeHeight tapered) (profileIndex.symm k) y| ≤ ↑(1 : ℝ≥0) * dist x y
  rcases profileIndex.symm k with (⟨i,j,b⟩ | a) | a
  · cases b
    · simpa [profileAffineHeight] using
        triangleHeight_upper_slope (roundedNodeHeight tapered) i j (L := 1) (by norm_num)
          (by simpa only [one_mul] using h.upper i j) x y
    · simpa [profileAffineHeight] using
        triangleHeight_lower_slope (roundedNodeHeight tapered) i j (L := 1) (by norm_num)
          (by simpa only [one_mul] using h.lower i j) x y
  · simp [profileAffineHeight]
  · simp [profileAffineHeight]

theorem taperedProfile_lipschitz_one_of_rise_budget {T : ABG4.Periodic.Phase → ℝ}
    (d : ABG4.TaperedGenerator.PeriodicGraphData T)
    (h : RoundedRiseBudget (roundedNodeHeight (ABG4.TaperedGenerator.taperRoot d))) :
    LipschitzWith 1 (ABG4.TaperedGenerator.profile d).height :=
  roundedProfile_lipschitz_one_of_rise_budget _ _ _ h

abbrev roundedTau : ℝ := ABG4.Certificate.tau

private theorem roundedTau_pos : 0 < roundedTau := by
  norm_num [roundedTau, ABG4.Certificate.tau, ABG4.Certificate.eps, ABG4.Certificate.delta]

private theorem rounding_unit_le_tau_sixteenth : 1 / (2 : ℝ) ^ 218 ≤ roundedTau / 16 := by
  norm_num [roundedTau, ABG4.Certificate.tau, ABG4.Certificate.eps, ABG4.Certificate.delta]

private noncomputable abbrev meshAxisVector (i : Fin 2) : Ambient 2 :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

noncomputable def jetEdgeError (F : Ambient 2 → ℝ) (a b ref : NodeIndex) (i : Fin 2) : ℝ :=
  |F (node b) - F (node a) -
    roundedTau * fderiv ℝ F (node ref) (EuclideanSpace.basisFun (Fin 2) ℝ i)|

/-- A common-corner Taylor estimate for the two edge directions of each triangle.
The common corner is essential, since independently bounded coordinate slopes
do not give the required Euclidean slope bound. -/
structure RoundedCornerJetBudget (F : Ambient 2 → ℝ) : Prop where
  lower : ∀ i j : Fin meshSize,
    jetEdgeError F (i.castSucc, j.castSucc) (i.succ, j.castSucc) (i.succ, j.castSucc) 0 ≤
      roundedTau / 16 ∧
    jetEdgeError F (i.succ, j.castSucc) (i.succ, j.succ) (i.succ, j.castSucc) 1 ≤
      roundedTau / 16
  upper : ∀ i j : Fin meshSize,
    jetEdgeError F (i.castSucc, j.succ) (i.succ, j.succ) (i.castSucc, j.succ) 0 ≤
      roundedTau / 16 ∧
    jetEdgeError F (i.castSucc, j.castSucc) (i.castSucc, j.succ) (i.castSucc, j.succ) 1 ≤
      roundedTau / 16

private theorem roundedRise_error_le (F : Ambient 2 → ℝ) (hF : ∀ x, F x ≤ 0)
    (a b : NodeIndex) :
    |(roundedNodeHeight F b - roundedNodeHeight F a) - (F (node b) - F (node a))| ≤
      1 / (2 : ℝ) ^ 218 := by
  have ha := roundedNodeHeight_bounds F a (hF _)
  have hb := roundedNodeHeight_bounds F b (hF _)
  apply abs_le.mpr
  constructor <;> linarith only [ha.1, ha.2.1, hb.1, hb.2.1]

private theorem roundedRise_error_jet (F : Ambient 2 → ℝ) (hF : ∀ x, F x ≤ 0)
    (a b ref : NodeIndex) (i : Fin 2) (h : jetEdgeError F a b ref i ≤ roundedTau / 16) :
    |roundedNodeHeight F b - roundedNodeHeight F a -
      roundedTau * fderiv ℝ F (node ref) (meshAxisVector i)| ≤ roundedTau / 8 := by
  let v := roundedTau * fderiv ℝ F (node ref) (meshAxisVector i)
  let r := roundedNodeHeight F b - roundedNodeHeight F a
  let z := F (node b) - F (node a)
  change |r - v| ≤ roundedTau / 8
  change |z - v| ≤ roundedTau / 16 at h
  have hr : |r - z| ≤ roundedTau / 16 :=
    (roundedRise_error_le F hF a b).trans rounding_unit_le_tau_sixteenth
  calc
    |r - v| = |(r - z) + (z - v)| := by congr 1; ring
    _ ≤ |r - z| + |z - v| := abs_add_le _ _
    _ ≤ roundedTau / 8 := by linarith

private theorem rounded_two_rise_sq_le {dF : Ambient 2 →L[ℝ] ℝ} (hD : ‖dF‖ ≤ (4 / 5 : ℝ))
    (a b : ℝ)
    (ha : |a - roundedTau * dF (meshAxisVector 0)| ≤ roundedTau / 8)
    (hb : |b - roundedTau * dF (meshAxisVector 1)| ≤ roundedTau / 8) :
    a ^ 2 + b ^ 2 ≤ roundedTau ^ 2 := by
  let u := roundedTau * dF (meshAxisVector 0)
  let v := roundedTau * dF (meshAxisVector 1)
  have hpair : u ^ 2 + v ^ 2 = roundedTau ^ 2 * ‖dF‖ ^ 2 := by
    have he := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual dF
    rw [Fin.sum_univ_two] at he
    dsimp [u, v, meshAxisVector]
    rw [he]
    ring
  have hDsq : ‖dF‖ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have huv : u ^ 2 + v ^ 2 ≤ roundedTau ^ 2 * (4 / 5 : ℝ) ^ 2 := by
    rw [hpair]
    exact mul_le_mul_of_nonneg_left hDsq (sq_nonneg _)
  have he₀ : (a - u) ^ 2 ≤ (roundedTau / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have he₁ : (b - v) ^ 2 ≤ (roundedTau / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith only [huv, he₀, he₁, sq_nonneg (a - (5 / 4 : ℝ) * u),
    sq_nonneg (b - (5 / 4 : ℝ) * v), sq_nonneg roundedTau]

/-- A tapered slope bound and common-corner Taylor estimates certify all rounded-node rise pairs. -/
theorem roundedRiseBudget_of_cornerJet (F : Ambient 2 → ℝ) (hF : ∀ x, F x ≤ 0)
    (hD : ∀ x, ‖fderiv ℝ F x‖ ≤ (4 / 5 : ℝ)) (ht : RoundedCornerJetBudget F) :
    RoundedRiseBudget (roundedNodeHeight F) := by
  constructor
  · intro i j
    exact rounded_two_rise_sq_le (hD (node (i.succ, j.castSucc))) _ _
      (roundedRise_error_jet F hF _ _ _ _ (ht.lower i j).1)
      (roundedRise_error_jet F hF _ _ _ _ (ht.lower i j).2)
  · intro i j
    exact rounded_two_rise_sq_le (hD (node (i.castSucc, j.succ))) _ _
      (roundedRise_error_jet F hF _ _ _ _ (ht.upper i j).1)
      (roundedRise_error_jet F hF _ _ _ _ (ht.upper i j).2)

/-- The Euclidean derivative of the actual rounded cap obeys the slope gate used
in the conormal and Jacobian calculations, including its a.e. interpretation. -/
theorem roundedProfile_graphSlope_sq_le_one (F : Ambient 2 → ℝ)
    (hF : ∀ x, F x ≤ 0) (hS : TaperedSupport F)
    (h : RoundedRiseBudget (roundedNodeHeight F)) (x : Ambient 2) :
    let a := graphSlope (fderiv ℝ (roundedProfile F hF hS).height x)
    a.1 ^ 2 + a.2 ^ 2 ≤ 1 := by
  dsimp only
  rw [graphSlope_sq_eq]
  have hnorm : ‖fderiv ℝ (roundedProfile F hF hS).height x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
      (roundedProfile_lipschitz_one_of_rise_budget F hF hS h)
  simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end ABG4.Rellich
