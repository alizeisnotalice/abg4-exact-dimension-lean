module

public import ABG4.PhysicalRingBands
public import ABG4.PhysicalEdgeFlux

@[expose] public section
namespace ABG4.PhysicalFiniteAgeCosts
open ABG4.PhysicalStage
open scoped BigOperators ENNReal

noncomputable def ringAgeCost (j : ℕ) : ℝ :=
  (19/10)*16*(19*octadicScale j+(Certificate.eta : ℝ))+
    6*(32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2)

noncomputable def groupAgeCost (s m : ℝ) (j : ℕ) : ℝ :=
  if j < 3 then (5/4)*s
  else if j < 56 then m+s*((Certificate.earlyRim : ℝ)+ringAgeCost j)
  else s*((Certificate.deepRim : ℝ)+ringAgeCost j)

private theorem octadicScale_sum_after_three_le (n : ℕ) :
    (∑ j ∈ Finset.range n, octadicScale (3+j)) ≤ (8:ℝ)⁻¹^3/(1-(8:ℝ)⁻¹) := by
  simp_rw [octadicScale_add,octadicScale,← inv_pow,← Finset.mul_sum]
  rw [geom_sum_eq (by norm_num : (8:ℝ)⁻¹ ≠ 1)]
  apply (mul_le_mul_iff_right₀ (by norm_num : 0 < (8:ℝ)⁻¹^3)).2
  have hh : 0 ≤ ((8:ℝ)⁻¹)^n := by positivity
  rw [show (8:ℝ)⁻¹-1 = -(7/8) by norm_num,show 1-(8:ℝ)⁻¹ = 7/8 by norm_num]
  have hf : ((8:ℝ)⁻¹^n-1)/(-(7/8)) = (1-(8:ℝ)⁻¹^n)/(7/8) := by ring
  rw [hf]
  simpa only [one_div] using div_le_div_of_nonneg_right (show 1-(8:ℝ)⁻¹^n ≤ 1 from sub_le_self _ hh)
    (show 0 ≤ (7/8:ℝ) by norm_num)

theorem ringAgeCost_sum :
    (∑ j ∈ Finset.range 8189, ringAgeCost (3+j)) ≤ (Certificate.ring : ℝ) := by
  have he (j : ℕ) : ringAgeCost (3+j) =
      ((19/10)*16*19)*octadicScale (3+j)+
      ((19/10)*16*(Certificate.eta : ℝ)+6*(32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2)) := by
    unfold ringAgeCost
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hG := mul_le_mul_of_nonneg_left (octadicScale_sum_after_three_le 8189)
    (show 0 ≤ ((19/10:ℝ)*16*19) by norm_num)
  refine (add_le_add hG le_rfl).trans_eq ?_
  norm_num [Certificate.ring,Certificate.eta]

/-- The sharp group coefficient sums exactly the three padded-square
charges, the two central collars, and the actual inner and outer rings. -/
theorem groupAgeCost_sum (s m : ℝ) (hs : 0 ≤ s)
    (hCore : (Certificate.coreLower (12/5) : ℝ)*s ≤ m) :
    (∑ j ∈ Finset.range 8192, groupAgeCost s m j) ≤ (Certificate.groupAge : ℝ)*m := by
  have eSmall : ∀ j ∈ Finset.range 3, groupAgeCost s m j = (5/4)*s := by
    intro j hj
    rw [groupAgeCost,ite_eq_left (Finset.mem_range.mp hj)]
  have eLarge : ∀ j : ℕ, groupAgeCost s m (3+j) =
      s*ringAgeCost (3+j)+(if j < 53 then m+s*(Certificate.earlyRim : ℝ)
        else s*(Certificate.deepRim : ℝ)) := by
    intro j
    unfold groupAgeCost
    rw [ite_eq_right (by omega : ¬ 3+j < 3)]
    by_cases hj : j < 53
    · rw [ite_eq_left hj,ite_eq_left (by omega : 3+j < 56)]
      ring
    · rw [ite_eq_right hj,ite_eq_right (by omega : ¬ 3+j < 56)]
      ring
  rw [show (8192:ℕ) = 3+8189 by decide,Finset.sum_range_add]
  rw [Finset.sum_congr rfl eSmall]
  simp_rw [eLarge,Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  have hRim : (∑ j ∈ Finset.range 8189, if j < 53 then m+s*(Certificate.earlyRim : ℝ)
      else s*(Certificate.deepRim : ℝ)) = 53*(m+s*(Certificate.earlyRim : ℝ))+
      8136*(s*(Certificate.deepRim : ℝ)) := by
    rw [show (8189:ℕ) = 53+8136 by decide,Finset.sum_range_add]
    have h₁ : ∀ j ∈ Finset.range 53, (if j < 53 then m+s*(Certificate.earlyRim : ℝ)
        else s*(Certificate.deepRim : ℝ)) = m+s*(Certificate.earlyRim : ℝ) :=
      fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    have h₂ : ∀ j ∈ Finset.range 8136,
        (if 53+j < 53 then m+s*(Certificate.earlyRim : ℝ) else s*(Certificate.deepRim : ℝ)) =
          s*(Certificate.deepRim : ℝ) := fun j _ => ite_eq_right (by omega)
    rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂]
    simp [nsmul_eq_mul]
    ring
  rw [hRim]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  have hsRing := mul_le_mul_of_nonneg_left ringAgeCost_sum hs
  rw [Finset.mul_sum] at hsRing
  let g := (Certificate.coreLower (12/5) : ℝ)
  have hg : 0 < g := by norm_num [g,Certificate.coreLower,Certificate.d,Certificate.a,Certificate.w]
  let C := (3*(5/4)+53*(Certificate.earlyRim:ℝ)+8136*(Certificate.deepRim:ℝ)+(Certificate.ring:ℝ))
  have hC : 0 ≤ C := by norm_num [C,Certificate.earlyRim,Certificate.deepRim,Certificate.ring,
    Certificate.c,Certificate.d,Certificate.a,Certificate.w,Certificate.eta]
  have hDiv : s ≤ m/g := (le_div_iff₀ hg).mpr (by simpa only [mul_comm] using hCore)
  have hEq : (Certificate.groupAge : ℝ) = C/g+53 := by
    push_cast [Certificate.groupAge]
    unfold C g
    ring
  rw [hEq]
  have hm := mul_le_mul_of_nonneg_left hDiv hC
  have he : C*(m/g) = C/g*m := by ring
  rw [he] at hm
  calc
    _ ≤ C*s+53*m := by unfold C; nlinarith only [hsRing]
    _ ≤ _ := by linarith only [hm]

end ABG4.PhysicalFiniteAgeCosts
