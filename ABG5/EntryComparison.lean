module

public import ABG5.EntropyDefect
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Abel

@[expose] public section

namespace ABG5

open MeasureTheory Set Metric Real Filter TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

/-- The open metric tube about a nonempty affine edge. -/
def entryTube {E : Type*} [MetricSpace E] (Edge : Set E) (width : ℝ) : Set E :=
  {x | infDist x Edge < width}

section AffineHoles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem segment_meets_frontier {D : Set E} {x y : E}
    (hx : x ∈ interior D) (hy : y ∈ interior Dᶜ) :
    (segment ℝ x y ∩ frontier D).Nonempty := by
  by_contra h
  have hcover : segment ℝ x y ⊆ interior D ∪ interior Dᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun z hz hf => h ⟨z, hz, hf⟩
  obtain ⟨z, _, hzD, hzC⟩ := (convex_segment x y (𝕜 := ℝ)).isPreconnected
    _ _ isOpen_interior isOpen_interior hcover
    ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
  exact interior_subset hzC (interior_subset hzD)

private theorem normal_perp_to_difference {Edge : Set E} {origin e₀ e₁ : E}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0)
    (hn₀ : ∀ q ∈ Edge, ⟪e₀, q - origin⟫_ℝ = 0)
    (hn₁ : ∀ q ∈ Edge, ⟪e₁, q - origin⟫_ℝ = 0) (d : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ⟪e, d⟫_ℝ = 0 ∧ ∀ q ∈ Edge, ⟪e, q - origin⟫_ℝ = 0 := by
  by_cases hd : ⟪e₀, d⟫_ℝ = 0
  · exact ⟨e₀, he₀, hd, hn₀⟩
  let v := ⟪e₁, d⟫_ℝ • e₀ - ⟪e₀, d⟫_ℝ • e₁
  have hdv : ⟪v, d⟫_ℝ = 0 := by
    simp only [v, inner_sub_left, real_inner_smul_left]
    ring
  have hve : ⟪v, e₁⟫_ℝ = -⟪e₀, d⟫_ℝ := by
    simp [v, inner_sub_left, real_inner_smul_left, horth, he₁]
  have hv : v ≠ 0 := fun hzero => hd (by simpa [hzero] using hve.symm)
  have hvnorm := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, by simp [real_inner_smul_left, hdv], ?_⟩
  · simp [norm_smul, hvnorm.ne']
  · intro q hq
    simp [v, inner_sub_left, real_inner_smul_left, hn₀ q hq, hn₁ q hq]

private theorem abs_inner_le_dist {v x y : E} (hv : ‖v‖ = 1) :
    |⟪v, x - y⟫_ℝ| ≤ dist x y := by
  simpa only [Real.norm_eq_abs, hv, one_mul, dist_eq_norm] using
    (norm_inner_le_norm (𝕜 := ℝ) v (x-y))

/-- Opposite phase corkscrews give a boundary-centered ball avoiding a
codimension-two tube. The corkscrews are taken at the quarter scale, so
the entire hole lies inside the half-scale ball. The two unit normals
give the direction perpendicular to the projected difference of the
corkscrew centers. -/
theorem affine_edge_hole {D Edge : Set E} (hEdge : Edge.Nonempty) {origin e₀ e₁ : E}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0)
    (hn₀ : ∀ q ∈ Edge, ⟪e₀, q - origin⟫_ℝ = 0)
    (hn₁ : ∀ q ∈ Edge, ⟪e₁, q - origin⟫_ℝ = 0) {x y z : E} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r/4)
    (hx : ball x ρ ⊆ D ∩ ball z (r/4))
    (hy : ball y ρ ⊆ Dᶜ ∩ ball z (r/4)) :
    ∃ p ∈ frontier D, ball p (ρ/8) ⊆ ball z (r/2) ∧
      Disjoint (ball p (ρ/8)) (entryTube Edge (ρ/4)) := by
  obtain ⟨e, he, hd, hp⟩ := normal_perp_to_difference he₀ he₁ horth hn₀ hn₁ (y-x)
  obtain ⟨v, hv, hvd, hvEdge, hvsign⟩ :
      ∃ v : E, ‖v‖ = 1 ∧ ⟪v, y - x⟫_ℝ = 0 ∧
        (∀ q ∈ Edge, ⟪v, q - origin⟫_ℝ = 0) ∧ 0 ≤ ⟪v, x - origin⟫_ℝ := by
    by_cases hs : 0 ≤ ⟪e, x - origin⟫_ℝ
    · exact ⟨e, he, hd, hp, hs⟩
    · refine ⟨-e, by simp [he], by simp [hd], fun q hq => by simp [hp q hq], ?_⟩
      simpa only [inner_neg_left, neg_nonneg] using le_of_not_ge hs
  let shift := (ρ/2) • v
  have hshift (u : E) : u + shift ∈ ball u ρ := by
    change dist (u + shift) u < ρ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hshift_sign (u : E) :
      ⟪v, u + shift - origin⟫_ℝ = ⟪v, u - origin⟫_ℝ + ρ/2 := by
    rw [show u + shift - origin = (u-origin) + shift by abel, inner_add_right]
    simp [shift, real_inner_smul_right, hv]
  have hsame : ⟪v, y - origin⟫_ℝ = ⟪v, x - origin⟫_ℝ := by
    rw [inner_sub_right] at hvd ⊢
    rw [inner_sub_right]
    linarith
  have hx' : x + shift ∈ interior D :=
    interior_maximal (fun _ hz => (hx hz).1) isOpen_ball (hshift x)
  have hy' : y + shift ∈ interior Dᶜ :=
    interior_maximal (fun _ hz => (hy hz).1) isOpen_ball (hshift y)
  obtain ⟨p, hpseg, hpbd⟩ := segment_meets_frontier hx' hy'
  have hz' : p ∈ ball z (r/4) :=
    (convex_ball z (r/4)).segment_subset (hx (hshift x)).2 (hy (hshift y)).2 hpseg
  have hpos : ρ/2 ≤ ⟪v, p - origin⟫_ℝ := by
    rcases hpseg with ⟨s, t, _, _, hst, rfl⟩
    have hrearr :
        s • (x+shift) + t • (y+shift) - origin =
          s • (x+shift-origin) + t • (y+shift-origin) := by
      simp only [smul_sub, ← add_sub_assoc, sub_add_eq_add_sub, sub_sub, ← add_smul, hst,
        one_smul]
    rw [hrearr, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hshift_sign, hshift_sign, hsame, ← add_mul, hst, one_mul]
    linarith
  refine ⟨p, hpbd, ?_, Set.disjoint_left.mpr ?_⟩
  · intro u hu
    have ht := dist_triangle u p z
    have hu' : dist u p < ρ/8 := hu
    have hz'' : dist p z < r/4 := hz'
    change dist u z < r/2
    linarith
  · intro u hu ht
    obtain ⟨q, hq, huq⟩ := (infDist_lt_iff hEdge).mp ht
    have hdiff : p-origin = (p-u) + (u-q) + (q-origin) := by abel
    rw [hdiff, inner_add_right, inner_add_right, hvEdge q hq, add_zero] at hpos
    have hpu := (le_abs_self _).trans (abs_inner_le_dist (x := p) (y := u) hv)
    have hqu := (le_abs_self _).trans (abs_inner_le_dist (x := u) (y := q) hv)
    have hup : dist u p < ρ/8 := hu
    rw [dist_comm] at hup
    linarith

private theorem affine_edge_normals [FiniteDimensional ℝ E] (K : Submodule ℝ E)
    (hK : 2 ≤ Module.finrank ℝ Kᗮ) :
    ∃ e₀ e₁ : E, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧
      (∀ q ∈ K, ⟪e₀, q⟫_ℝ = 0) ∧ (∀ q ∈ K, ⟪e₁, q⟫_ℝ = 0) := by
  let basis := stdOrthonormalBasis ℝ Kᗮ
  let i : Fin (Module.finrank ℝ Kᗮ) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ Kᗮ) := ⟨1, by omega⟩
  have hij : i ≠ j := fun hij => by cases congrArg Fin.val hij
  exact ⟨basis i, basis j, basis.norm_eq_one i, basis.norm_eq_one j,
    basis.orthonormal.inner_eq_zero hij,
    (K.mem_orthogonal' _).mp (basis i).property, (K.mem_orthogonal' _).mp (basis j).property⟩

/-- In finite-dimensional Euclidean geometry, two dimensions in the
orthogonal complement supply the normals used in the affine-edge hole. -/
theorem affine_submodule_edge_hole [FiniteDimensional ℝ E] {D : Set E}
    (K : Submodule ℝ E) (hK : 2 ≤ Module.finrank ℝ Kᗮ) (origin : E)
    {x y z : E} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r/4)
    (hx : ball x ρ ⊆ D ∩ ball z (r/4)) (hy : ball y ρ ⊆ Dᶜ ∩ ball z (r/4)) :
    ∃ p ∈ frontier D, ball p (ρ/8) ⊆ ball z (r/2) ∧
      Disjoint (ball p (ρ/8)) (entryTube {q | q-origin ∈ K} (ρ/4)) := by
  obtain ⟨e₀, e₁, h₀, h₁, he, hn₀, hn₁⟩ := affine_edge_normals K hK
  exact affine_edge_hole ⟨origin, show origin-origin ∈ K by simp⟩ h₀ h₁ he
    (fun q hq => hn₀ (q-origin) hq) (fun q hq => hn₁ (q-origin) hq) hρ hρr hx hy

end AffineHoles

section TubeDecay

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]

/-- A separated covering consumes a fixed fraction of the thick tube in
holes disjoint from the thin tube. Doubling is stated at the two radii
used in the proof, and support on the boundary is a measure hypothesis. -/
theorem entryTube_step {μ : Measure E} {S Edge : Set E} (hS : μ Sᶜ = 0)
    {θ η C r R : ℝ} (hθ₁ : θ ≤ 1) (hη : 0 < η) (hC : 0 ≤ C)
    (hr : 0 < r) (x : E) (hfin : μ (ball x (R+r)) ≠ ∞)
    (hhole : ∀ z ∈ S, ∃ p ∈ S, ball p (η*r) ⊆ ball z (r/2) ∧
      Disjoint (ball p (η*r)) (entryTube Edge (θ*r)))
    (hdoubling : ∀ p ∈ S, μ (ball p (4*r)) ≤ ENNReal.ofReal C * μ (ball p (η*r))) :
    μ.real (entryTube Edge (θ*r) ∩ ball x R) ≤
      (C/(1+C)) * μ.real (entryTube Edge (2*r) ∩ ball x (R+r)) := by
  classical
  let thin := entryTube Edge (θ*r) ∩ ball x R
  let thick := entryTube Edge (2*r) ∩ ball x (R+r)
  let centers := thin ∩ S
  obtain ⟨c, hc, hd, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball centers id (fun _ => r/2) (r/2)
      (fun _ _ => le_rfl) 4 (by norm_num)
  have hcCount : c.Countable := hd.countable_of_isOpen
    (fun _ _ => isOpen_ball) (fun z _ => ⟨z, mem_ball_self (half_pos hr)⟩)
  have : Countable c := hcCount
  let hcS (i : c) : (i : E) ∈ S := (hc i.property).2
  choose p hp hpball hpdisj using fun i : c => hhole i.val (hcS i)
  let hole (i : c) := ball (p i) (η*r)
  let holes := ⋃ i, hole i
  have hhole_disj : Pairwise (fun i j : c => Disjoint (hole i) (hole j)) := by
    intro i j hij
    exact (hd i.property j.property (fun he => hij (Subtype.ext he))).mono
      (hpball i) (hpball j)
  have hholes_m : MeasurableSet holes := MeasurableSet.iUnion fun _ => isOpen_ball.measurableSet
  have hholes_eq : μ holes = ∑' i, μ (hole i) :=
    measure_iUnion hhole_disj (fun _ => isOpen_ball.measurableSet)
  have hholes_sub : holes ⊆ thick := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hi' : dist z i.val < r/2 := hpball i hi
    have hiThin : i.val ∈ thin := (hc i.property).1
    have ha : infDist i.val Edge < θ*r := hiThin.1
    have hb : dist i.val x < R := hiThin.2
    have hLip : infDist z Edge - infDist i.val Edge ≤ dist z i.val := by
      have hh := (lipschitz_infDist_pt Edge).dist_le_mul z i.val
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using (le_abs_self _).trans hh
    have hθr := mul_le_mul_of_nonneg_right hθ₁ hr.le
    change infDist z Edge < 2*r ∧ dist z x < R+r
    exact ⟨by linarith, by linarith [dist_triangle z i.val x]⟩
  have hthin_sub : thin ⊆ thick := by
    intro z hz
    have hθr := mul_le_mul_of_nonneg_right hθ₁ hr.le
    change infDist z Edge < 2*r ∧ dist z x < R+r
    exact ⟨lt_of_lt_of_le hz.1 (by linarith), lt_of_lt_of_le hz.2 (by linarith)⟩
  have hthin_disj : Disjoint thin holes := Set.disjoint_left.mpr fun z hz hh => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact (Set.disjoint_left.mp (hpdisj i)) hi hz.1
  have hcenters_cover : centers ⊆ ⋃ i : c, ball i.val (2*r) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := hcover z hz
    have h := hzi (mem_ball_self (half_pos hr))
    change dist z i < 4*(r/2) at h
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, show dist z i < 2*r by linarith⟩
  have hdom (i : c) : μ (ball i.val (2*r)) ≤ ENNReal.ofReal C * μ (hole i) := by
    have hip : dist (p i) i.val < r/2 := hpball i (mem_ball_self (mul_pos hη hr))
    refine (measure_mono (fun z hz => ?_)).trans (hdoubling (p i) (hp i))
    have hz' : dist z i.val < 2*r := hz
    change dist z (p i) < 4*r
    linarith [dist_triangle z i.val (p i), dist_comm i.val (p i)]
  have hmass : μ thin ≤ ENNReal.ofReal C * μ holes := by
    rw [← measure_inter_conull hS, hholes_eq, ← ENNReal.tsum_mul_left]
    exact (measure_mono hcenters_cover).trans ((measure_iUnion_le _).trans (tsum_le_tsum hdom))
  have hthickFin : μ thick ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
  have hhFin : μ holes ≠ ∞ := ne_top_of_le_ne_top hthickFin (measure_mono hholes_sub)
  have hreal1 : μ.real thin ≤ C * μ.real holes := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhFin) hmass
  have hreal2 : μ.real thin + μ.real holes ≤ μ.real thick := by
    rw [← measureReal_union hthin_disj hholes_m (ne_top_of_le_ne_top hthickFin
      (measure_mono hthin_sub)) hhFin]
    exact measureReal_mono (union_subset hthin_sub hholes_sub) hthickFin
  calc
    μ.real thin ≤ (C * μ.real thick)/(1+C) := by
      apply (le_div_iff₀ (by linarith : 0 < 1+C)).mpr
      have hm := mul_le_mul_of_nonneg_left hreal2 hC
      linarith
    _ = _ := by ring

omit [BorelSpace E] [SeparableSpace E] in
/-- A tube-widening contraction iterates to a power estimate on every width.
The auxiliary ball radius is the original radius plus the current tube
width, so all intermediate balls lie in the final doubled ball. -/
theorem entryTube_power_of_step {μ : Measure E} {Edge : Set E} (x : E)
    (hfin : ∀ r : ℝ, μ (ball x r) ≠ ∞) {θ κ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hstep : ∀ r > 0, ∀ R : ℝ,
      μ.real (entryTube Edge (θ*r) ∩ ball x R) ≤
        κ * μ.real (entryTube Edge (2*r) ∩ ball x (R+r))) :
    ∀ R > 0, ∀ u : ℝ, 0 < u → u < 1 →
      μ.real (entryTube Edge (u*R) ∩ ball x R) ≤
        κ⁻¹ * u^(log κ / log (θ/2)) * μ.real (ball x (2*R)) := by
  let b := θ/2
  have hb : 0 < b := half_pos hθ
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let exponent := log κ / log b
  have he₀ : 0 < exponent := div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁) (Real.log_neg hb hb₁)
  have hlogb := (Real.log_neg hb hb₁).ne
  have he : b^exponent = κ := by
    rw [Real.rpow_def_of_pos hb, show log b * exponent = log κ by dsimp [exponent]; field_simp,
      Real.exp_log hκ]
  intro R hR u hu hu₁
  let F (v : ℝ) := μ.real (entryTube Edge v ∩ ball x (R+v))
  have hF (v : ℝ) (hv : 0 < v) : F (b*v) ≤ κ * F v := by
    have hs₁ : θ*(v/2) = b*v := by dsimp [b]; ring
    have hs₂ : 2*(v/2) = v := by ring
    have hr : (R+b*v)+(v/2) ≤ R+v := by
      have hm := mul_le_mul_of_nonneg_right hθ₁ hv.le
      dsimp [b]
      linarith
    have hsub : entryTube Edge v ∩ ball x ((R+b*v)+(v/2)) ⊆
        entryTube Edge v ∩ ball x (R+v) := inter_subset_inter_right _ (ball_subset_ball hr)
    have hh := hstep (v/2) (half_pos hv) (R+b*v)
    rw [hs₁, hs₂] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (ne_top_of_le_ne_top
      (hfin _) (measure_mono inter_subset_right))) hκ.le)
  have hgeom (n : ℕ) : F (b^n*R) ≤ κ^n * F R := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (hF (b^n*R) (mul_pos (pow_pos hb _) hR)).trans
        (mul_le_mul_of_nonneg_left ih hκ.le)
  obtain ⟨n, hlow, hhigh⟩ := exists_nat_pow_near_of_lt_one hu hu₁.le hb hb₁
  have hp : (b^(n+1))^exponent = κ^(n+1) := by
    rw [← he, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le,
      mul_comm]
  have hkpow : κ^n ≤ κ⁻¹ * u^exponent := by
    have hupp := Real.rpow_le_rpow (pow_nonneg hb.le (n+1)) hlow.le he₀.le
    rw [hp] at hupp
    calc
      κ^n = κ⁻¹ * κ^(n+1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr hκ.le)
  have hsmall : entryTube Edge (u*R) ∩ ball x R ⊆
      entryTube Edge (b^n*R) ∩ ball x (R+b^n*R) := by
    refine inter_subset_inter ?_ (ball_subset_ball (le_add_of_nonneg_right (by positivity)))
    intro z hz
    exact (show infDist z Edge < u*R from hz).trans_le
      (mul_le_mul_of_nonneg_right hhigh hR.le)
  have hlarge : F R ≤ μ.real (ball x (2*R)) := by
    dsimp [F]
    rw [two_mul]
    exact measureReal_mono inter_subset_right (hfin _)
  exact ((measureReal_mono hsmall (ne_top_of_le_ne_top (hfin _) (measure_mono inter_subset_right))).trans
    (hgeom n)).trans (mul_le_mul hkpow hlarge ENNReal.toReal_nonneg (by positivity))

omit [BorelSpace E] [SeparableSpace E] in
private theorem uniform_doubling_at_ratio {μ : Measure E} {S : Set E}
    {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hd : ∀ p ∈ S, ∀ r > 0, μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, ∀ r > 0,
      μ (ball p (4*r)) ≤ ENNReal.ofReal C * μ (ball p (η*r)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4/η) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨B^N, pow_pos hB _, ?_⟩
  intro p hp r hr
  have hiter (n : ℕ) (t : ℝ) (ht : 0 < t) :
      μ (ball p ((2:ℝ)^n*t)) ≤ (ENNReal.ofReal B)^n * μ (ball p t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (hd p hp _ (mul_pos (by positivity) ht)).trans (by gcongr)
  have hratio : 4*r ≤ (2:ℝ)^N*(η*r) := by
    have hn := (div_le_iff₀ hη).mp hN.le
    have hr' := mul_le_mul_of_nonneg_right hn hr.le
    simpa only [mul_assoc] using hr'
  rw [ENNReal.ofReal_pow hB.le]
  exact (measure_mono (ball_subset_ball hratio)).trans (hiter N _ (mul_pos hη hr))

end TubeDecay

section AffineDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]

/-- Uniform two-sided corkscrews and boundary doubling give power decay
near an affine subspace of codimension at least two. The constants are
uniform in that subspace, its translation, and the tested ball. -/
theorem affine_edge_tube_decay {μ : Measure E} {D : Set E}
    (hfin : ∀ x : E, ∀ r : ℝ, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B)
    (hcorkscrew : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y : E,
      ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4))
    (hdoubling : ∀ p ∈ frontier D, ∀ r > 0,
      μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (K : Submodule ℝ E), 2 ≤ Module.finrank ℝ Kᗮ →
      ∀ origin x : E, ∀ R > 0, ∀ u : ℝ, 0 < u → u < 1 →
        μ.real (entryTube {q | q-origin ∈ K} (u*R) ∩ ball x R) ≤
          C * u^γ * μ.real (ball x (2*R)) := by
  obtain ⟨C, hC, hscale⟩ := uniform_doubling_at_ratio hB (show 0 < a/8 by positivity) hdoubling
  let κ := C/(1+C)
  have hdenom : 0 < 1+C := by linarith
  have hκ : 0 < κ := div_pos hC hdenom
  have hκ₁ : κ < 1 := (div_lt_iff₀ hdenom).mpr (by linarith)
  let γ := log κ / log ((a/4)/2)
  have hb : 0 < (a/4)/2 := by positivity
  have hb₁ : (a/4)/2 < 1 := by linarith
  have hγ : 0 < γ := div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁) (Real.log_neg hb hb₁)
  refine ⟨κ⁻¹, γ, inv_pos.mpr hκ, hγ, ?_⟩
  intro K hK origin x
  have hstep (r : ℝ) (hr : 0 < r) (R : ℝ) :
      μ.real (entryTube {q | q-origin ∈ K} ((a/4)*r) ∩ ball x R) ≤
        κ * μ.real (entryTube {q | q-origin ∈ K} (2*r) ∩ ball x (R+r)) := by
    refine entryTube_step hsupp (show a/4 ≤ 1 by linarith) (show 0 < a/8 by positivity)
      hC.le hr x (hfin _ _) ?_ (fun p hp => hscale p hp r hr)
    intro z hz
    obtain ⟨p, q, hp, hq⟩ := hcorkscrew z hz r hr
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using
      affine_submodule_edge_hole K hK origin (mul_pos ha hr)
        (by linarith [mul_le_mul_of_nonneg_right ha₁ hr.le]) hp hq
  exact entryTube_power_of_step x (hfin x) (show 0 < a/4 by positivity)
    (show a/4 ≤ 1 by linarith) hκ hκ₁ hstep

end AffineDecay

section EntryPower

variable {X : Type*} [MeasurableSpace X]

private theorem strip_optimize {m n C A γ cutoff : ℝ} (hn₀ : 0 ≤ n) (hn₁ : n ≤ 1)
    (hA : 0 < A) (hγ : 0 < γ) (hc : 0 < cutoff)
    (h : ∀ δ, 0 < δ → δ < cutoff → m ≤ C * (δ^(-A) * n + δ^γ)) :
    m ≤ C * ((cutoff/2)^(-A) + (cutoff/2)^γ) * n^(γ/(A+γ)) := by
  have hsum : 0 < A+γ := add_pos hA hγ
  rcases hn₀.eq_or_lt with hn | hn
  · rw [← hn, Real.zero_rpow (div_pos hγ hsum).ne', mul_zero]
    have htend : Tendsto (fun δ : ℝ => C * δ ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have hc' := (continuous_const.mul (Real.continuous_rpow_const hγ.le) :
        Continuous (fun δ : ℝ => C * δ ^ γ)).continuousAt (x := 0)
      have hlim := hc'.continuousWithinAt (s := Ioi 0)
      change Tendsto (fun δ : ℝ => C * δ ^ γ) (𝓝[>] 0) (𝓝 (C * 0 ^ γ)) at hlim
      simpa [Real.zero_rpow hγ.ne'] using hlim
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hc)] with δ hδ₀ hδ₁
    simpa [← hn] using h δ hδ₀ hδ₁
  let b := 1/(A+γ)
  let d := cutoff/2
  have hb : 0 < b := one_div_pos.mpr hsum
  have hd : 0 < d := half_pos hc
  let δ := d * n^b
  have hδ : 0 < δ := mul_pos hd (Real.rpow_pos_of_pos hn _)
  have hδc : δ < cutoff := by
    have hw : n^b ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hn.le hn₁ hb.le
    exact (mul_le_of_le_one_right hd.le hw).trans_lt (half_lt_self hc)
  have he₁ : b * -A + 1 = γ/(A+γ) := by
    dsimp [b]
    field_simp
    ring
  have he₂ : b * γ = γ/(A+γ) := by dsimp [b]; ring
  have hpow : n^(b * -A) * n = n^(γ/(A+γ)) := by
    calc
      _ = n^(b * -A) * n^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn, he₁]
  calc
    m ≤ C * (δ^(-A) * n + δ^γ) := h δ hδ hδc
    _ = C * ((cutoff/2)^(-A) + (cutoff/2)^γ) * n^(γ/(A+γ)) := by
      dsimp only [δ]
      rw [Real.mul_rpow hd.le (Real.rpow_nonneg hn.le _),
        Real.mul_rpow hd.le (Real.rpow_nonneg hn.le _),
        ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le, mul_assoc, hpow, he₂]
      dsimp [d]
      ring

/-- Countable disjointization transfers a common local flux inequality
to all measurable subsets of the covered retained region. -/
theorem entry_measureReal_le_of_countable_cover {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    {F : Set X} (hF : MeasurableSet F) (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : F ⊆ ⋃ n, U n)
    (hlocal : ∀ n, ∀ G : Set X, MeasurableSet G → G ⊆ U n → μ.real G ≤ C * ν.real G) :
    μ.real F ≤ C * ν.real F := by
  let V (n : ℕ) := F ∩ U n
  let A := disjointed V
  have hA (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.disjointed (fun j => hF.inter (hU j)) n
  have huv : (⋃ n, A n) = F := by
    dsimp only [A]
    rw [iUnion_disjointed]
    change (⋃ n, F ∩ U n) = F
    rw [← inter_iUnion, inter_eq_left.mpr hcover]
  have hμ : μ F = ∑' n, μ (A n) := by
    rw [← huv, measure_iUnion (disjoint_disjointed V) hA]
  have hν : ν F = ∑' n, ν (A n) := by
    rw [← huv, measure_iUnion (disjoint_disjointed V) hA]
  have hdom (n : ℕ) : μ (A n) ≤ ENNReal.ofReal C * ν (A n) := by
    have hn := ENNReal.ofReal_le_ofReal
      (hlocal n (A n) (hA n) ((disjointed_subset V n).trans inter_subset_right))
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (measure_ne_top ν _)] using hn
  have hmass : μ F ≤ ENNReal.ofReal C * ν F := by
    rw [hμ, hν, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hdom
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν F)) hmass

/-- Once the normalized flux comparison away from the wall and the wall
strip estimate are available, the optimized entry estimate is an eventwise
power comparison. The positive cutoff can be chosen uniformly for a family
of normalized entries. -/
theorem measurePowerBound_of_wall_strip {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (wallStrip : ℝ → Set X)
    {C A γ cutoff : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (hγ : 0 < γ) (hc : 0 < cutoff)
    (hlocal : ∀ δ, 0 < δ → δ < cutoff → ∀ F : Set X, MeasurableSet F →
      F ⊆ (wallStrip δ)ᶜ → μ.real F ≤ C * δ^(-A) * ν.real F)
    (hmeas : ∀ δ, MeasurableSet (wallStrip δ))
    (hstrip : ∀ δ, 0 < δ → δ < cutoff → μ.real (wallStrip δ) ≤ C * δ^γ) :
    MeasurePowerBound μ ν (C * ((cutoff/2)^(-A) + (cutoff/2)^γ)) (γ/(A+γ)) := by
  intro F hF
  refine strip_optimize ENNReal.toReal_nonneg measureReal_le_one hA hγ hc ?_
  intro δ hδ hcδ
  let good := F \ wallStrip δ
  have hgood := hlocal δ hδ hcδ good (hF.diff (hmeas δ)) (sdiff_subset_compl _ _)
  have hbound : ν.real good ≤ ν.real F := measureReal_mono sdiff_subset
  have hsub : F ⊆ good ∪ wallStrip δ := by
    intro z hz
    by_cases hw : z ∈ wallStrip δ
    · exact Or.inr hw
    · exact Or.inl ⟨hz, hw⟩
  calc
    μ.real F ≤ μ.real good + μ.real (wallStrip δ) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ C * δ^(-A) * ν.real F + C * δ^γ :=
      add_le_add (hgood.trans (mul_le_mul_of_nonneg_left hbound
        (mul_nonneg hC (Real.rpow_nonneg hδ.le _)))) (hstrip δ hδ hcδ)
    _ = C * (δ^(-A) * ν.real F + δ^γ) := by ring

/-- The two-way form of the entry estimate, assuming the local normalized
flux inequalities on a countable cover and the two wall-strip tails. The
analytic NTA, boundary-Harnack, and flux inputs enter through these hypotheses. -/
theorem entry_power_bounds_of_local_wall_comparison {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (wallStrip : ℝ → Set X) (U : ℝ → ℕ → Set X)
    {C A γ cutoff : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (hγ : 0 < γ) (hc : 0 < cutoff)
    (hlocal : ∀ δ, 0 < δ → δ < cutoff → ∀ n, ∀ F : Set X, MeasurableSet F →
      F ⊆ U δ n → μ.real F ≤ C * δ^(-A) * ν.real F ∧
        ν.real F ≤ C * δ^(-A) * μ.real F)
    (hmeas : ∀ δ, MeasurableSet (wallStrip δ)) (hU : ∀ δ n, MeasurableSet (U δ n))
    (hcover : ∀ δ, 0 < δ → δ < cutoff → (wallStrip δ)ᶜ ⊆ ⋃ n, U δ n)
    (hstrip : ∀ δ, 0 < δ → δ < cutoff →
      μ.real (wallStrip δ) ≤ C * δ^γ ∧ ν.real (wallStrip δ) ≤ C * δ^γ) :
    0 < γ/(A+γ) ∧ γ/(A+γ) < 1 ∧
      MeasurePowerBound μ ν (C * ((cutoff/2)^(-A) + (cutoff/2)^γ)) (γ/(A+γ)) ∧
      MeasurePowerBound ν μ (C * ((cutoff/2)^(-A) + (cutoff/2)^γ)) (γ/(A+γ)) := by
  have hpos := div_pos hγ (add_pos hA hγ)
  have hlt : γ/(A+γ) < 1 := (div_lt_one (add_pos hA hγ)).mpr (by linarith)
  refine ⟨hpos, hlt, ?_, ?_⟩
  · refine measurePowerBound_of_wall_strip wallStrip hC hA hγ hc ?_ hmeas
      (fun δ hδ hδc => (hstrip δ hδ hδc).1)
    intro δ hδ hδc F hF hsub
    exact entry_measureReal_le_of_countable_cover (by positivity) hF (U δ) (hU δ)
      (hsub.trans (hcover δ hδ hδc)) (fun n G hG hGU => (hlocal δ hδ hδc n G hG hGU).1)
  · refine measurePowerBound_of_wall_strip wallStrip hC hA hγ hc ?_ hmeas
      (fun δ hδ hδc => (hstrip δ hδ hδc).2)
    intro δ hδ hδc F hF hsub
    exact entry_measureReal_le_of_countable_cover (by positivity) hF (U δ) (hU δ)
      (hsub.trans (hcover δ hδ hδc)) (fun n G hG hGU => (hlocal δ hδ hδc n G hG hGU).2)

end EntryPower

end ABG5
