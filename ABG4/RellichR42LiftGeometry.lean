module

public import ABG4.RellichR42ResidualValue
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ABG4.Periodic

open ABG4.RoundedGenerator ABG4.TaperedGenerator Harmonic Set
open scoped ContDiff

noncomputable section

abbrev r42MeshWidth : ℝ := (Certificate.tau : ℝ)

theorem r42MeshWidth_pos : 0 < r42MeshWidth := by norm_num [r42MeshWidth, Certificate.tau, Certificate.eps, Certificate.delta]

private theorem r42MeshWidth_sq_quantum : (1 : ℝ)/2^218 ≤ r42MeshWidth := by
  norm_num [r42MeshWidth, Certificate.tau, Certificate.eps, Certificate.delta]

private theorem node_coord_distance {x : Ambient 2} {i j : Fin meshSize}
    (hx : cellCoordinate 0 i x ∈ Icc (0:ℝ) 1)
    (hy : cellCoordinate 1 j x ∈ Icc (0:ℝ) 1)
    (a b : Bool) :
    dist (node (if a then i.succ else i.castSucc, if b then j.succ else j.castSucc)) x ≤
      2 * r42MeshWidth := by
  let n : NodeIndex := (if a then i.succ else i.castSucc, if b then j.succ else j.castSucc)
  let t := r42MeshWidth
  have hsub (k : Fin 2) : (node n).ofLp k - x.ofLp k =
      t * (meshCoordinate k (node n) - meshCoordinate k x) := by
    rw [meshCoordinate_apply, meshCoordinate_apply]
    dsimp [t]
    field_simp [r42MeshWidth_pos.ne']
    ring
  have hunit {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (s : Bool) :
      |(if s then 1 else 0) - r| ≤ 1 := by
    have h₀ := hr.1
    have h₁ := hr.2
    cases s <;> norm_num <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₀ : |(node n).ofLp 0 - x.ofLp 0| ≤ t := by
    rw [hsub, abs_mul, abs_of_nonneg r42MeshWidth_pos.le]
    apply mul_le_of_le_one_right r42MeshWidth_pos.le
    have h := hunit hx a
    simp only [cellCoordinate_apply] at h
    rw [meshCoordinate_node_first]
    cases a <;> simpa [n, Nat.cast_add, sub_sub_eq_add_sub, add_comm (1 : ℝ)] using h
  have h₁ : |(node n).ofLp 1 - x.ofLp 1| ≤ t := by
    rw [hsub, abs_mul, abs_of_nonneg r42MeshWidth_pos.le]
    apply mul_le_of_le_one_right r42MeshWidth_pos.le
    have h := hunit hy b
    simp only [cellCoordinate_apply] at h
    rw [meshCoordinate_node_second]
    cases b <;> simpa [n, Nat.cast_add, sub_sub_eq_add_sub, add_comm (1 : ℝ)] using h
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) r42MeshWidth_pos.le)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs₀ := (sq_le_sq₀ (abs_nonneg _) r42MeshWidth_pos.le).2 h₀
  have hs₁ := (sq_le_sq₀ (abs_nonneg _) r42MeshWidth_pos.le).2 h₁
  rw [sq_abs] at hs₀ hs₁
  exact (add_le_add hs₀ hs₁).trans (by nlinarith only [sq_nonneg t])

private theorem weighted_error {a b c u v w R : ℝ} (_hR : 0 ≤ R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w = 1)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) :
    |a*u+b*v+c*w| ≤ R := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ (|a*u|+|b*v|) + R*w := add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_right hc hw)
    _ ≤ R*u + R*v + R*w := by
      rw [abs_mul, abs_of_nonneg hu, abs_mul, abs_of_nonneg hv]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hu)
        (mul_le_mul_of_nonneg_right hb hv)) le_rfl
    _ = R := by rw [← mul_add, ← mul_add, hs, mul_one]

/-- First-order rounded height proximity. This needs only the slope, not a
Hessian estimate or the differentiated trace error. -/
theorem r42_height_lift_gap
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hLip : LipschitzWith 1 (taperRoot d))
    (x : Ambient 2) :
    |(profile d).height x - taperRoot d x| ≤ 3 * r42MeshWidth := by
  let P := taperRoot d
  let C := (Certificate.c : ℝ)
  by_cases hcentral : x.ofLp 0 ∈ Icc (-C) C ∧ x.ofLp 1 ∈ Icc (-C) C
  · obtain ⟨⟨i,j,b⟩,hx⟩ := exists_triangleCell x hcentral.1 hcentral.2
    let r := roundedNodeHeight P
    let e (k : NodeIndex) := r k - P x
    have he (a b : Bool) :
        |e (if a then i.succ else i.castSucc, if b then j.succ else j.castSucc)| ≤
          3 * r42MeshWidth := by
      let n : NodeIndex := (if a then i.succ else i.castSucc, if b then j.succ else j.castSucc)
      obtain ⟨hn, hn', _⟩ := roundedNodeHeight_bounds P n (taperRoot_depth d _).2
      have hc : |r n - P (node n)| ≤ r42MeshWidth := by
        rw [abs_of_nonneg (sub_nonneg.mpr hn)]
        exact (sub_lt_iff_lt_add.mpr (by simpa [r, add_comm] using hn')).le.trans r42MeshWidth_sq_quantum
      have hd := (hLip.dist_le_mul (node n) x).trans
        (by simpa only [NNReal.coe_one, one_mul] using node_coord_distance hx.1 hx.2.1 a b)
      rw [Real.dist_eq] at hd
      change |r n - P x| ≤ _
      calc
        _ ≤ |r n - P (node n)| + |P (node n) - P x| := abs_sub_le _ _ _
        _ ≤ _ := by linarith only [hc, hd]
    have h₀ := he false false
    have h₁ := he false true
    have h₂ := he true false
    have h₃ := he true true
    change |(roundedProfile P _ _).height x - P x| ≤ _
    rw [roundedProfile_height_triangle _ _ _ hx]
    cases b
    · let u := cellCoordinate 0 i x
      let v := cellCoordinate 1 j x
      have hle : u ≤ v := hx.2.2
      have hId : triangleHeight r (i,j,false) x - P x =
          e (i.castSucc,j.castSucc)*(1-v) + e (i.castSucc,j.succ)*(v-u) +
            e (i.succ,j.succ)*u := by
        rw [triangleHeight_upper]
        dsimp [r,e,u,v]
        ring
      rw [hId]
      exact weighted_error (by linarith [r42MeshWidth_pos]) (sub_nonneg.mpr hx.2.1.2) (sub_nonneg.mpr hle)
        hx.1.1 (by ring) h₀ h₁ h₃
    · let u := cellCoordinate 0 i x
      let v := cellCoordinate 1 j x
      have hle : v ≤ u := hx.2.2
      have hId : triangleHeight r (i,j,true) x - P x =
          e (i.castSucc,j.castSucc)*(1-u) + e (i.succ,j.castSucc)*(u-v) +
            e (i.succ,j.succ)*v := by
        rw [triangleHeight_lower]
        dsimp [r,e,u,v]
        ring
      rw [hId]
      exact weighted_error (by linarith [r42MeshWidth_pos]) (sub_nonneg.mpr hx.1.2) (sub_nonneg.mpr hle)
        hx.2.1.1 (by ring) h₀ h₂ h₃
  · have hx' : x.ofLp 0 ≤ -C ∨ C ≤ x.ofLp 0 ∨ x.ofLp 1 ≤ -C ∨ C ≤ x.ofLp 1 := by
      have h := not_and_or.mp hcentral
      rcases h with h | h
      · have h' := not_and_or.mp (show ¬(-C ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ C) from h)
        exact h'.elim (fun hh ↦ Or.inl (lt_of_not_ge hh).le)
          (fun hh ↦ Or.inr (Or.inl (lt_of_not_ge hh).le))
      · have h' := not_and_or.mp (show ¬(-C ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ C) from h)
        exact h'.elim (fun hh ↦ Or.inr (Or.inr (Or.inl (lt_of_not_ge hh).le)))
          (fun hh ↦ Or.inr (Or.inr (Or.inr (lt_of_not_ge hh).le)))
    have hc : core + width ≤ C := by norm_num [core, width, C, Certificate.c, Certificate.a, Certificate.w]
    have hs : core + width ≤ |x.ofLp 0| ∨ core + width ≤ |x.ofLp 1| := by
      rcases hx' with h|h|h|h
      · exact Or.inl (hc.trans ((by linarith only [h] : C ≤ -x.ofLp 0).trans (neg_le_abs _)))
      · exact Or.inl (hc.trans (h.trans (le_abs_self _)))
      · exact Or.inr (hc.trans ((by linarith only [h] : C ≤ -x.ofLp 1).trans (neg_le_abs _)))
      · exact Or.inr (hc.trans (h.trans (le_abs_self _)))
    have hZ : P x = 0 := taperRoot_off_core d x hs
    have hP : (profile d).height x = 0 :=
      roundedProfile_height_outer _ _ _ x hx'
    change |(profile d).height x - P x| ≤ _
    rw [hP, hZ, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) r42MeshWidth_pos.le

#print axioms r42_height_lift_gap

end

end ABG4.Periodic
