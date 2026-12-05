module

public import ABG4.PhysicalCarleson
public import ABG4.RellichR42FarExterior
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace ABG4.Periodic

open Filter Harmonic MeasureTheory Metric Set
open ABG4.PhysicalCarleson ABG4.PhysicalEntropyFar ABG4.PhysicalLongLag
open scoped ENNReal Pointwise Topology

noncomputable section

private def farCapBox (a b p : ℝ) : Set (Ambient 3) :=
  (WithLp.ofLp (p := 2)) ⁻¹' univ.pi (fun i : Fin 3 ↦
    if i = 2 then Ioc (-b) (-a) else Icc (-p) p)

private theorem measurableSet_farCapBox (a b p : ℝ) :
    MeasurableSet (farCapBox a b p) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).measurable
    (MeasurableSet.univ_pi fun i ↦ by split_ifs <;>
      first | exact measurableSet_Ioc | exact measurableSet_Icc)

private theorem volume_farCapBox {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p) :
    volume (farCapBox a b p) = ENNReal.ofReal ((2*p)^2*(b-a)) := by
  rw [farCapBox, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi (fun i ↦ by split_ifs <;>
      first | exact measurableSet_Ioc | exact measurableSet_Icc)).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_three]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true, Real.volume_Ioc, Real.volume_Icc]
  rw [show p - -p = 2*p by ring, show -a - -b = b-a by ring,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), pow_two]

private theorem farCapBox_subset_radial {a b p : ℝ}
    (ha : 0 < a) (hSphere : 2*p^2+b^2 < 1)
    (hCone : (49/100:ℝ)*(2*p^2+a^2) ≤ a^2) :
    farCapBox a b p ⊆ Ioo (0:ℝ) 1 • ((↑) '' lowerCap3 : Set (Ambient 3)) := by
  rintro y hy
  rw [farCapBox, mem_preimage, mem_univ_pi] at hy
  have h0 := abs_le.mpr (show y.ofLp 0 ∈ Icc (-p) p from hy 0)
  have h1 := abs_le.mpr (show y.ofLp 1 ∈ Icc (-p) p from hy 1)
  have h2 : y.ofLp 2 ∈ Ioc (-b) (-a) := hy 2
  have hNeg : y.ofLp 2 < 0 := h2.2.trans_lt (neg_lt_zero.mpr ha)
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hNeg)
  have hRad : ‖y‖^2 = y.ofLp 0^2+y.ofLp 1^2+y.ofLp 2^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hS0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hS1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hAbs : |y.ofLp 2| ≤ b := by rw [abs_of_neg hNeg]; linarith only [h2.1]
  have hS2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hZ := pow_le_pow_left₀ ha.le (show a ≤ -(y.ofLp 2) by linarith only [h2.2]) 2
  simp only [sq_abs, neg_sq] at hS0 hS1 hS2 hZ
  have hN : ‖y‖ < 1 := by nlinarith only [hRad,hS0,hS1,hS2,hSphere,hn.le]
  let u : Ambient 3 := ‖y‖⁻¹ • y
  have hUnorm : ‖u‖ = 1 := by
    rw [show u = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  let v : UnitSphere 3 := ⟨u, mem_sphere_zero_iff_norm.mpr hUnorm⟩
  have hV : v ∈ lowerCap3 := by
    change ‖y‖⁻¹ * y.ofLp 2 ≤ -(7/10:ℝ)
    rw [← div_eq_inv_mul, div_le_iff₀ hn]
    have hh : (7/10:ℝ)*‖y‖ ≤ -(y.ofLp 2) := by
      apply (sq_le_sq₀ (by positivity) (by linarith only [hNeg])).mp
      rw [mul_pow, neg_sq]
      nlinarith only [hRad,hS0,hS1,hZ,hCone]
    linarith only [hh]
  refine ⟨‖y‖, ⟨hn,hN⟩, u, ⟨v,hV,rfl⟩, ?_⟩
  change ‖y‖ • (‖y‖⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- Two disjoint rational boxes certify at least one twentieth of the
sphere probability in the lower cap used by the coarse cone construction. -/
theorem r42_lowerCap3_mass :
    ENNReal.ofReal (1/20) ≤ unitSphereProbability 3 lowerCap3 := by
  let μ := (volume : Measure (Ambient 3))
  let S := Ioo (0:ℝ) 1 • ((↑) '' lowerCap3 : Set (Ambient 3))
  let A := farCapBox (21/64) (1/2) (15/64)
  let B := farCapBox (1/2) (55/64) (23/64)
  have hDisj : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hyA hyB
    change y ∈ farCapBox _ _ _ at hyA hyB
    rw [farCapBox, mem_preimage, mem_univ_pi] at hyA hyB
    have hA : y.ofLp 2 ∈ Ioc (-(1/2:ℝ)) (-(21/64:ℝ)) := hyA 2
    have hB : y.ofLp 2 ∈ Ioc (-(55/64:ℝ)) (-(1/2:ℝ)) := hyB 2
    exact hA.1.not_ge hB.2
  have hVol : ENNReal.ofReal (7321/32768) ≤ μ S := by
    have hSub : A ∪ B ⊆ S := union_subset
      (farCapBox_subset_radial (by norm_num) (by norm_num) (by norm_num))
      (farCapBox_subset_radial (by norm_num) (by norm_num) (by norm_num))
    have h := measure_mono (μ := μ) hSub
    rw [measure_union hDisj (measurableSet_farCapBox _ _ _),
      volume_farCapBox (by norm_num) (by norm_num), volume_farCapBox (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    convert h using 2 <;> norm_num [A, B]
  have hBall : μ (ball 0 1) = ENNReal.ofReal (4*Real.pi/3) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num
    congr 1
    ring
  have hUpper : μ (ball 0 1) ≤ ENNReal.ofReal (21/5) := by
    rw [hBall]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_d2])
  have hCoeff : ENNReal.ofReal (1/20) * μ.toSphere univ ≤
      (3:ℝ≥0∞) * ENNReal.ofReal (7321/32768) := by
    rw [Measure.toSphere_apply_univ, show Module.finrank ℝ (Ambient 3) = 3 by simp]
    calc
      _ ≤ ENNReal.ofReal (1/20) * ((3:ℝ≥0∞) * ENNReal.ofReal (21/5)) :=
        mul_le_mul_right (mul_le_mul_right hUpper _) _
      _ ≤ _ := by
        rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/20),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hNe : μ.toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ, show Module.finrank ℝ (Ambient 3) = 3 by simp, hBall]
    exact mul_ne_zero (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hFin : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  rw [unitSphereProbability, smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hNe) (Or.inl hFin)).2
  calc
    _ ≤ (3:ℝ≥0∞) * ENNReal.ofReal (7321/32768) := hCoeff
    _ ≤ (3:ℝ≥0∞) * μ S := mul_le_mul_right hVol _
    _ = _ := by rw [μ.toSphere_apply' measurableSet_lowerCap3]; simp [S]

theorem r42_survival_eighth_of_shellCone {D : Set (Ambient 3)} (hD : IsOpen D)
    {z p : Ambient 3} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ D) (hpClose : dist p z ≤ R/8) (hCone : ShellCone D z (2*R)) :
    harmonicMeasure (D ∩ ball z R) p D ≤ ENNReal.ofReal escapeRatio := by
  have hRest : (1:ℝ≥0∞) - ENNReal.ofReal (14/405) = ENNReal.ofReal escapeRatio := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 14/405)]
    congr 1
    norm_num [escapeRatio]
  rw [← hRest]
  apply survival_eighth_of_shellCone_of_cap_mass hD hR hp hpClose hCone ENNReal.ofReal_ne_top
  intro q hq
  have h := harmonicMeasure_lowerCapRadius3_of_mass hR hq r42_lowerCap3_mass
  rwa [← ENNReal.ofReal_mul (by norm_num), show (56/81:ℝ)*(1/20) = 14/405 by norm_num] at h

private theorem farShell_frontier_distance {D : Set (Ambient 3)} (hD : IsOpen D)
    {y : Ambient 3} (j : ℕ) (hy : y ∈ frontier (escapeWindow D 0 j)) (hyD : y ∈ D) :
    ‖y‖ = (1/2:ℝ)*16^j := by
  let r : ℝ := 1/2*16^j
  have hCl : closure (escapeWindow D 0 j) ⊆ closedBall 0 r :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hLe := mem_closedBall.mp (hCl hy.1)
  have hGe : r ≤ dist y 0 := le_of_not_gt fun hl ↦
    hy.2 ((hD.inter isOpen_ball).interior_eq.symm ▸ (show y ∈ escapeWindow D 0 j from ⟨hyD, hl⟩))
  rw [← dist_zero_right]
  exact le_antisymm hLe hGe

/-- The exact shell recurrence input for the site pullback, obtained by
transporting the physical exit laws under the site similarity. -/
theorem r42_actual_site_escape_step {D : Set (Ambient 3)} (hD : IsOpen D)
    (o : Ambient 3) {t : ℝ} (ht : 0 < t)
    (hCone : ∀ R > 0, ShellCone D o R) :
    ∀ j y, y ∈ frontier (escapeWindow (r42PostSiteDomain D o t) 0 j) →
      y ∈ r42PostSiteDomain D o t →
      harmonicMeasure (escapeWindow (r42PostSiteDomain D o t) 0 (j+1)) y
        (r42PostSiteDomain D o t) ≤ ENNReal.ofReal escapeRatio := by
  intro j y hy hyD
  let D' := r42PostSiteDomain D o t
  let R : ℝ := (1/2)*16^(j+1)
  let F := exitSimilarity o ht (LinearIsometryEquiv.refl ℝ (Ambient 3))
  have hF (z : Ambient 3) : F z = o+t • z := by rfl
  have hFRadius (z : Ambient 3) : dist (F z) o = t*‖z‖ := by
    rw [hF, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hD' := r42PostSiteDomain_isOpen hD o t
  have hFD : F '' D' = D := by
    change F '' (F ⁻¹' D) = D
    exact F.surjective.image_preimage _
  have hFR : F '' escapeWindow D' 0 (j+1) = D ∩ ball o (t*R) := by
    rw [escapeWindow, Set.image_inter F.injective, hFD]
    congr 1
    ext x
    rw [← F.apply_symm_apply x]
    simp only [F.injective.mem_set_image, mem_ball, hFRadius, dist_zero_right]
    exact (mul_lt_mul_iff_right₀ ht).symm
  have hNear : dist (F y) o ≤ t*R/8 := by
    rw [hFRadius, farShell_frontier_distance hD' j hy hyD]
    dsimp [R]
    rw [pow_succ]
    linarith only [show 0 ≤ t*(16:ℝ)^j by positivity]
  have hRad : 0 < t*R := by dsimp [R]; positivity
  have hExit := harmonicMeasure_similarity_apply_image o ht
    (LinearIsometryEquiv.refl ℝ (Ambient 3))
    (show IsOpen (escapeWindow D' 0 (j+1)) from hD'.inter isOpen_ball)
    hD'.measurableSet y
  change harmonicMeasure (F '' escapeWindow D' 0 (j+1)) (F y) (F '' D') = _ at hExit
  rw [hFR, hFD] at hExit
  rw [← hExit]
  exact r42_survival_eighth_of_shellCone hD hRad hyD hNear (hCone _ (by positivity))

#print axioms r42_lowerCap3_mass
#print axioms r42_actual_site_escape_step

end

end ABG4.Periodic
