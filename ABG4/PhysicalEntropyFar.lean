module

public import ABG4.PhysicalEntropyNear
import Harmonic.CorkscrewEscape
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Far shared-boundary entropy

The shell estimates use the Green flux's escape probabilities and local
square-flux integrals, with the constants used for the physical site.
-/

@[expose] public section

namespace ABG4.PhysicalEntropyFar
open Set MeasureTheory Filter Harmonic
open scoped ENNReal BigOperators

noncomputable def escapeRatio : ℝ := 391 / 405

private theorem escape_pos : 0 < escapeRatio := by norm_num [escapeRatio]
private theorem escape_lt_one : escapeRatio < 1 := by norm_num [escapeRatio]

noncomputable def shellRadius : ℕ → ℝ
  | 0 => 1/3
  | n+1 => 16^(n+1)

private theorem strictMono_shellRadius : StrictMono shellRadius := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => norm_num [shellRadius]
  | succ j => simp only [shellRadius]; exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)

private theorem shellRadius_cofinal : Tendsto shellRadius atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 16 by norm_num)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  cases j <;> simp_all [shellRadius]

/-- A physical radial shell. Endpoint spheres are assigned to the outer
interval so no assumption about their flux is needed. -/
noncomputable def radialShell {X : Type*} [MetricSpace X] (o : X) (j : ℕ) : Set X :=
  (fun x => dist x o) ⁻¹' Ico (shellRadius j) (shellRadius (j+1))

theorem measurable_radialShell {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (o : X) (j : ℕ) : MeasurableSet (radialShell o j) :=
  (continuous_id.dist continuous_const).measurable measurableSet_Ico

theorem radialShell_disjoint {X : Type*} [MetricSpace X] (o : X) :
    Pairwise (fun i j => Disjoint (radialShell o i) (radialShell o j)) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  apply disjoint_left.mpr
  intro x hi hj
  exact (hi.2.trans_le (strictMono_shellRadius.monotone (Nat.succ_le_of_lt h))).not_ge hj.1

theorem iUnion_radialShell {X : Type*} [MetricSpace X] (o : X) :
    (⋃ j, radialShell o j) = {x | (1/3:ℝ) ≤ dist x o} := by
  have h : (⋃ j, Ico (shellRadius j) (shellRadius (j+1))) = Ici (shellRadius 0) := by
    exact iUnion_Ico_map_succ_eq_Ici (fun j => strictMono_shellRadius.monotone (Nat.zero_le j))
        (not_bddAbove_of_tendsto_atTop shellRadius_cofinal)
  unfold radialShell
  rw [← preimage_iUnion, h]
  rfl

noncomputable def productCap (j : ℕ) : ℝ := (2:ℝ)^(20000+2100*j)

noncomputable def shellBudget (j : ℕ) : ℝ :=
  escapeRatio^j * (20001 + 2101*(j:ℝ))

private theorem shellBudget_nonneg (j : ℕ) : 0 ≤ shellBudget j := by
  unfold shellBudget
  positivity [escape_pos]

private theorem shell_log_bound (j : ℕ) :
    Real.log (1 + productCap j / escapeRatio^j) ≤ 20001+2101*(j:ℝ) := by
  have hpow : (1:ℝ) ≤ (2:ℝ)^(20000+2101*j) := one_le_pow₀ (by norm_num)
  have hInv : escapeRatio⁻¹ ≤ 2 := by norm_num [escapeRatio]
  have h1 : productCap j / escapeRatio^j ≤ (2:ℝ)^(20000+2101*j) := by
    calc
      _ = (2:ℝ)^(20000+2100*j) * (escapeRatio⁻¹)^j := by
        rw [div_eq_mul_inv, inv_pow, productCap]
      _ ≤ (2:ℝ)^(20000+2100*j) * 2^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_pos.mpr escape_pos).le hInv _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have h2 : 1 + productCap j / escapeRatio^j ≤ (2:ℝ)^(20000+2101*j+1) := by
    calc
      _ ≤ (2:ℝ)^(20000+2101*j) + 2^(20000+2101*j) := add_le_add hpow h1
      _ = _ := by rw [pow_succ, mul_two]
  have hPos : 0 < 1 + productCap j / escapeRatio^j :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (by unfold productCap; positivity) (pow_pos escape_pos _).le)
  calc
    _ ≤ Real.log ((2:ℝ)^(20000+2101*j+1)) := Real.log_le_log hPos h2
    _ = ((20000+2101*j+1:ℕ):ℝ)*Real.log 2 := Real.log_pow _ _
    _ ≤ _ := by
      have hLog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ ((20000+2101*j+1:ℕ):ℝ)*1 :=
          mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
        _ = _ := by push_cast; ring

private theorem shellBudget_sum :
    Summable shellBudget ∧ (∑' j, shellBudget j) < 2^24 := by
  have h₀ := hasSum_geometric_of_lt_one escape_pos.le escape_lt_one
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖escapeRatio‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos escape_pos]; exact escape_lt_one)
  have h := (h₀.mul_left (20001:ℝ)).add (h₁.mul_left (2101:ℝ))
  have hSum : HasSum shellBudget
      (20001*(1-escapeRatio)⁻¹ + 2101*(escapeRatio/(1-escapeRatio)^2)) := by
    convert h using 1
    funext j
    unfold shellBudget
    ring
  exact ⟨hSum.summable, by rw [hSum.tsum_eq]; norm_num [escapeRatio]⟩

section WeightedShell

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}

/-- On one shell the logarithmic moment is controlled by its actual
product moment and the fixed geometric upper bound on its Green mass.
The upper tangent of the logarithm avoids dividing by the actual mass,
including on a shell of zero exit mass. -/
theorem shell_log_moment {b q : X → ℝ} (j : ℕ)
    (hb : Integrable b σ) (hq : AEStronglyMeasurable q σ)
    (hProd : Integrable (fun x => b x*q x) σ)
    (hB0 : 0 ≤ᵐ[σ] b) (hQ0 : 0 ≤ᵐ[σ] q)
    (hMass : (∫ x, b x ∂σ) ≤ escapeRatio^j)
    (hMoment : (∫ x, b x*q x ∂σ) ≤ productCap j) :
    Integrable (fun x => b x*Real.log (1+q x)) σ ∧
    (∫ x, b x*Real.log (1+q x) ∂σ) ≤ shellBudget j := by
  have hLog : AEMeasurable (fun x => Real.log (1+q x)) σ :=
    Real.measurable_log.comp_aemeasurable ((aemeasurable_const (b := (1:ℝ))).add hq.aemeasurable)
  have hInt : Integrable (fun x => b x*Real.log (1+q x)) σ := by
    apply hProd.mono' (hb.aestronglyMeasurable.mul hLog.aestronglyMeasurable)
    filter_upwards [hB0, hQ0] with x hb hq
    change 0 ≤ b x at hb
    change 0 ≤ q x at hq
    change ‖b x*Real.log (1+q x)‖ ≤ b x*q x
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+q x by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (Real.log_nonneg (by linarith)))]
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  refine ⟨hInt, ?_⟩
  let M := escapeRatio^j
  let C := productCap j
  let A := 1+C/M
  let d := Real.log A+A⁻¹-1
  have hMp : 0 < M := by positivity [escape_pos]
  have hA : 0 < A := by dsimp [A, C, productCap]; positivity
  have hd : 0 ≤ d := by
    dsimp [d]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hA)
    rw [Real.log_inv] at h
    linarith
  have hU := integral_mono_ae hInt ((hb.const_mul d).add (hProd.const_mul A⁻¹)) (by
    filter_upwards [hB0, hQ0] with x hb hq
    change 0 ≤ b x at hb
    change 0 ≤ q x at hq
    change b x * Real.log (1+q x) ≤ d*b x+A⁻¹*(b x*q x)
    have hp : 0 < 1+q x := by linarith
    have ht := Real.log_le_sub_one_of_pos (div_pos hp hA)
    rw [Real.log_div hp.ne' hA.ne'] at ht
    calc
      _ ≤ b x*(Real.log A+(1+q x)/A-1) := mul_le_mul_of_nonneg_left (by linarith) hb
      _ = _ := by dsimp [d]; rw [div_eq_mul_inv]; ring)
  have hAM : A*M = M+C := by dsimp [A]; field_simp
  have hEq : A⁻¹*(M+C) = M := by rw [← hAM, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  simp only [Pi.add_apply, integral_add (hb.const_mul d) (hProd.const_mul A⁻¹), integral_const_mul] at hU
  calc
    _ ≤ d*(∫ x, b x ∂σ)+A⁻¹*(∫ x, b x*q x ∂σ) := hU
    _ ≤ d*M+A⁻¹*C :=
      add_le_add (mul_le_mul_of_nonneg_left hMass hd) (mul_le_mul_of_nonneg_left hMoment (inv_nonneg.mpr hA.le))
    _ = M*Real.log A := by dsimp only [d]; linarith only [hEq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (shell_log_bound j) hMp.le

end WeightedShell

section CapCovers

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}

private theorem cover_from_labels {J X : Type*} [Fintype J] [MetricSpace X]
    {S : Set X} {r : ℝ} (label : S → J)
    (hDist : ∀ x y : S, label x = label y → dist x.val y.val < r) :
    ∃ C : Finset X, C.card ≤ Fintype.card J ∧ (↑C : Set X) ⊆ S ∧
      S ⊆ ⋃ z ∈ C, Metric.ball z r := by
  classical
  let I := {l : J // ∃ x : S, label x = l}
  let center (i : I) := (Classical.choose i.property).val
  have hCenter (i : I) : center i ∈ S := (Classical.choose i.property).property
  let C := (Finset.univ : Finset I).image center
  refine ⟨C, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le.trans_eq Finset.card_univ).trans (Fintype.card_subtype_le _)
  · intro z hz
    simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨i, hi⟩ := hz
    exact hi ▸ hCenter i
  · intro x hx
    let y : S := ⟨x, hx⟩
    let i : I := ⟨label y, ⟨y, rfl⟩⟩
    let z : S := Classical.choose i.property
    have hLabel : label z = label y := Classical.choose_spec i.property
    have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
    have hc : center i ∈ C := Finset.mem_image_of_mem center hi
    have hd : x ∈ Metric.ball (center i) r := hDist y z hLabel.symm
    exact mem_iUnion.mpr ⟨center i, mem_iUnion.mpr ⟨hc, hd⟩⟩

/-- A cubic cover by caps centered on the set being covered. Cubes have
side `2⁻¹³`, so balls of radius `2⁻¹²` around their selected points
already cover the set. Its cardinality fits the shell budget. -/
theorem shell_cap_cover (o : Ambient 3) (j : ℕ) {S : Set (Ambient 3)}
    (hS : S ⊆ Metric.ball o (16^(j+1))) :
    ∃ C : Finset (Ambient 3), C.card ≤ 2^(70+12*j) ∧ (↑C : Set (Ambient 3)) ⊆ S ∧
      S ⊆ ⋃ z ∈ C, Metric.ball z ((1:ℝ)/2^12) := by
  classical
  let R : ℝ := 16^(j+1)
  let K : ℕ := 2^(4*j+18)
  let u (x : S) (i : Fin 3) := (x.val.ofLp i - o.ofLp i + R)*(2:ℝ)^13
  have hCoord (x : S) (i : Fin 3) : |x.val.ofLp i - o.ofLp i| < R := by
    have h := PiLp.norm_apply_le (x.val-o) i
    change ‖x.val.ofLp i-o.ofLp i‖ ≤ ‖x.val-o‖ at h
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    exact h.trans_lt (hS x.property)
  have h0 (x : S) (i : Fin 3) : 0 ≤ u x i := by
    have h := (abs_lt.mp (hCoord x i)).1
    dsimp [u]
    positivity [show 0 < x.val.ofLp i-o.ofLp i+R by linarith]
  have hK : 2*R*(2:ℝ)^13 = K := by
    unfold R K
    push_cast
    have h16 : (16:ℝ)^(j+1) = 2^(4*(j+1)) := by rw [pow_mul]; norm_num
    rw [h16]
    calc
      _ = ((2:ℝ)^1 * 2^(4*(j+1))) * 2^13 := by rw [pow_one]
      _ = (2:ℝ)^(1+4*(j+1)+13) := by rw [← pow_add, ← pow_add]
      _ = _ := by congr 1; omega
  have hLt (x : S) (i : Fin 3) : u x i < K := by
    rw [← hK]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have h := (abs_lt.mp (hCoord x i)).2
    linarith
  let label (x : S) (i : Fin 3) : Fin K :=
    ⟨⌊u x i⌋₊, (Nat.floor_lt (h0 x i)).2 (hLt x i)⟩
  have hDist (y z : S) (hLabel : label y = label z) : dist y.val z.val < (1:ℝ)/2^12 := by
    have hClose (k : Fin 3) : |y.val.ofLp k - z.val.ofLp k| < (1:ℝ)/2^13 := by
      have hEq : ⌊u y k⌋₊ = ⌊u z k⌋₊ := congrArg Fin.val (congrFun hLabel k)
      have hloY := Nat.floor_le (h0 y k)
      have hloZ := Nat.floor_le (h0 z k)
      have hhiY := Nat.lt_floor_add_one (u y k)
      have hhiZ := Nat.lt_floor_add_one (u z k)
      rw [hEq] at hloY hhiY
      dsimp [u] at hloY hloZ hhiY hhiZ
      rw [abs_lt]
      constructor <;> norm_num at hloY hloZ hhiY hhiZ ⊢ <;> linarith only [hloY, hloZ, hhiY, hhiZ]
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ)/2^12)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have h2 (k : Fin 3) : ‖(y.val-z.val).ofLp k‖^2 < ((1:ℝ)/2^13)^2 := by
      change ‖y.val.ofLp k - z.val.ofLp k‖^2 < _
      rw [Real.norm_eq_abs]
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr (hClose k)
    norm_num at h2 ⊢
    linarith [h2 0, h2 1, h2 2]
  obtain ⟨C, hC, hCenter, hCover⟩ := cover_from_labels label hDist
  refine ⟨C, hC.trans ?_, hCenter, hCover⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show K = 2^(4*j+18) by rfl,
    ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The bound on the larger cap containing a radius-2⁻¹² cutoff.
The factor 2^16 at the central corkscrew and the stated Carleson and
dyadic Harnack factors fit in this value bound. -/
noncomputable def oldValueCap (j : ℕ) : ℝ := (2:ℝ)^(10000+1024*j)

theorem cap_harnack_multiplier (j : ℕ) :
    (2:ℝ)^16 * 2^3840 * (2^128)^(8*j+48) = oldValueCap j := by
  rw [oldValueCap, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

private theorem cap_product_integral {b q : X → ℝ} (j : ℕ)
    (hb : AEStronglyMeasurable b σ) (hq : AEStronglyMeasurable q σ)
    (hb₂ : Integrable (fun x => (b x)^2) σ) (hq₂ : Integrable (fun x => (q x)^2) σ)
    (hB : (∫ x, (b x)^2 ∂σ) ≤ (2:ℝ)^20)
    (hQ : (∫ x, (q x)^2 ∂σ) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    Integrable (fun x => b x*q x) σ ∧ (∫ x, b x*q x ∂σ) ≤ 2^20*oldValueCap j := by
  let K := oldValueCap j
  have hK : 0 < K := by unfold K oldValueCap; positivity
  have hl : ∀ x, |b x*q x| ≤ (K/2)*(b x)^2 + (K⁻¹/2)*(q x)^2 := by
    intro x
    rw [abs_mul, ← sq_abs (b x), ← sq_abs (q x)]
    apply (mul_le_mul_iff_of_pos_right hK).mp
    rw [show ((K/2)*|b x|^2+(K⁻¹/2)*|q x|^2)*K =
      ((K*|b x|)^2 + |q x|^2)/2 by field_simp]
    nlinarith only [sq_nonneg (K*|b x| - |q x|)]
  have hD := (hb₂.const_mul (K/2)).add (hq₂.const_mul (K⁻¹/2))
  have hp : Integrable (fun x => b x*q x) σ :=
    hD.mono' (hb.mul hq) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using hl x)
  refine ⟨hp, ?_⟩
  have h := integral_mono_ae hp hD (ae_of_all _ fun x => (le_abs_self _).trans (hl x))
  simp only [Pi.add_apply, integral_add (hb₂.const_mul (K/2)) (hq₂.const_mul (K⁻¹/2)),
    integral_const_mul] at h
  calc
    _ ≤ _ := h
    _ ≤ K/2 * (2:ℝ)^20 + K⁻¹/2 * ((2:ℝ)^20*K^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
        (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ = _ := by change _ = (2:ℝ)^20*K; field_simp; ring

/-- The finite cap cover need not be disjoint. Integrability and the
mixed square-flux bound pass to the shell by monotonicity under the sum
of the restricted surface measures. -/
theorem shell_product_of_cap_cover {ι : Type*} [Fintype ι] {S : Set X}
    (cap : ι → Set X) (j : ℕ) (hCover : S ⊆ ⋃ i, cap i)
    (hCard : Fintype.card ι ≤ 2^(70+12*j))
    {b q : X → ℝ} (hb : AEStronglyMeasurable b σ) (hq : AEStronglyMeasurable q σ)
    (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hb₂ : ∀ i, IntegrableOn (fun x => (b x)^2) (cap i) σ)
    (hq₂ : ∀ i, IntegrableOn (fun x => (q x)^2) (cap i) σ)
    (hB : ∀ i, (∫ x in cap i, (b x)^2 ∂σ) ≤ (2:ℝ)^20)
    (hQ : ∀ i, (∫ x in cap i, (q x)^2 ∂σ) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    IntegrableOn (fun x => b x*q x) S σ ∧ (∫ x in S, b x*q x ∂σ) ≤ productCap j := by
  let ν := Measure.sum (fun i => σ.restrict (cap i))
  have hCap i := cap_product_integral j
    (hb.mono_measure Measure.restrict_le_self) (hq.mono_measure Measure.restrict_le_self)
    (hb₂ i) (hq₂ i) (hB i) (hQ i)
  have hInt : Integrable (fun x => b x*q x) ν :=
    integrable_sum_measure (fun i => (hCap i).1) (hasSum_fintype _).summable
  have hν : σ.restrict S ≤ ν :=
    (Measure.restrict_mono hCover le_rfl).trans Measure.restrict_iUnion_le
  have hNonneg : 0 ≤ᵐ[ν] fun x => b x*q x := by
    apply Measure.ae_sum_iff.2
    intro i
    exact ae_restrict_of_ae (by
      filter_upwards [hb0, hq0] with x hx hy
      exact mul_nonneg hx hy)
  refine ⟨hInt.mono_measure hν, ?_⟩
  have hCardR : (Fintype.card ι : ℝ) ≤ (2:ℝ)^(70+12*j) := by exact_mod_cast hCard
  calc
    _ ≤ ∫ x, b x*q x ∂ν := integral_mono_measure hν hNonneg hInt
    _ = ∑ i, ∫ x in cap i, b x*q x ∂σ := by rw [integral_sum_measure hInt, tsum_fintype]
    _ ≤ ∑ _i : ι, (2:ℝ)^20*oldValueCap j := Finset.sum_le_sum fun i _ => (hCap i).2
    _ = (Fintype.card ι:ℝ)*((2:ℝ)^20*oldValueCap j) := by simp
    _ ≤ (2:ℝ)^(70+12*j)*((2:ℝ)^20*oldValueCap j) :=
      mul_le_mul_of_nonneg_right hCardR (by unfold oldValueCap; positivity)
    _ ≤ productCap j := by
      rw [oldValueCap, productCap, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Sum the actual Green-flux logarithmic moment over disjoint radial
shells. Both integrability and the fixed constant follow from the same
summable majorants. -/
theorem shell_log_moment_sum {S : ℕ → Set X} (hMeas : ∀ j, MeasurableSet (S j))
    (hDisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    {b q : X → ℝ} (hb : Integrable b σ) (hq : AEStronglyMeasurable q σ)
    (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hmass : ∀ j, (∫ x in S j, b x ∂σ) ≤ escapeRatio^j)
    (hProd : ∀ j, IntegrableOn (fun x => b x*q x) (S j) σ)
    (hMoment : ∀ j, (∫ x in S j, b x*q x ∂σ) ≤ productCap j) :
    IntegrableOn (fun x => b x*Real.log (1+q x)) (⋃ j, S j) σ ∧
    (∫ x in ⋃ j, S j, b x*Real.log (1+q x) ∂σ) < 2^24 := by
  let f := fun x => b x*Real.log (1+q x)
  have hS j := shell_log_moment j (hb.integrableOn (s := S j))
    (hq.mono_measure Measure.restrict_le_self) (hProd j)
    (ae_restrict_of_ae hb0) (ae_restrict_of_ae hq0) (hmass j) (hMoment j)
  have hNonneg : 0 ≤ᵐ[σ] f := by
    filter_upwards [hb0, hq0] with x hb0 hq0
    change 0 ≤ q x at hq0
    exact mul_nonneg hb0 (Real.log_nonneg (by linarith))
  have hNorm j : (∫ x in S j, ‖f x‖ ∂σ) = ∫ x in S j, f x ∂σ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := S j) hNonneg] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  have hs : Summable (fun j => ∫ x in S j, ‖f x‖ ∂σ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j =>
      by rw [hNorm]; exact (hS j).2) shellBudget_sum.1
  have hInt : IntegrableOn f (⋃ j, S j) σ :=
    integrableOn_iUnion_of_summable_integral_norm (fun j => (hS j).1) hs
  refine ⟨hInt, ?_⟩
  rw [integral_iUnion hMeas hDisj hInt]
  have hSums : Summable (fun j => ∫ x in S j, f x ∂σ) :=
    hs.congr fun j => hNorm j
  exact (hSums.tsum_le_tsum (fun j => (hS j).2) shellBudget_sum.1).trans_lt shellBudget_sum.2

end CapCovers

section FarEntropy

/-- Local square-flux estimates on the finite cap covers suffice for the
full radial logarithmic moment. Both caps and target are measured with
the supplied physical surface measure. -/
theorem radial_log_moment_of_cap_covers {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure X} {o : X} {N : ℕ → ℕ} (cap : ∀ j, Fin (N j) → Set X)
    (hCover : ∀ j, radialShell o j ⊆ ⋃ i, cap j i)
    (hCount : ∀ j, N j ≤ 2^(70+12*j))
    {b q : X → ℝ} (hb : Integrable b σ) (hq : AEStronglyMeasurable q σ)
    (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hMass : ∀ j, (∫ x in radialShell o j, b x ∂σ) ≤ escapeRatio^j)
    (hb₂ : ∀ j i, IntegrableOn (fun x => (b x)^2) (cap j i) σ)
    (hq₂ : ∀ j i, IntegrableOn (fun x => (q x)^2) (cap j i) σ)
    (hB : ∀ j i, (∫ x in cap j i, (b x)^2 ∂σ) ≤ (2:ℝ)^20)
    (hQ : ∀ j i, (∫ x in cap j i, (q x)^2 ∂σ) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    IntegrableOn (fun x => b x*Real.log (1+q x)) {x | (1/3:ℝ) ≤ dist x o} σ ∧
    (∫ x in {x | (1/3:ℝ) ≤ dist x o}, b x*Real.log (1+q x) ∂σ) < 2^24 := by
  have hProd j := shell_product_of_cap_cover (cap j) j (hCover j)
    (by simpa only [Fintype.card_fin] using hCount j) hb.aestronglyMeasurable hq hb0 hq0
    (hb₂ j) (hq₂ j) (hB j) (hQ j)
  rw [← iUnion_radialShell o]
  exact shell_log_moment_sum (measurable_radialShell o) (radialShell_disjoint o)
    hb hq hb0 hq0 hMass (fun j => (hProd j).1) (fun j => (hProd j).2)

/-- The logarithmic moment on the actual far boundary from local cap
estimates at each of its points. The proof supplies the finite covers,
using centers on the far boundary itself. -/
theorem far_boundary_log_moment_of_local_caps {σ : Measure (Ambient 3)} {o : Ambient 3}
    {far : Set (Ambient 3)} (hFar : MeasurableSet far)
    (hRadial : far ⊆ {x | (1/3:ℝ) ≤ dist x o})
    {b q : Ambient 3 → ℝ} (hb : Integrable b σ) (hq : AEStronglyMeasurable q σ)
    (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hMass : ∀ j, (∫ x in far ∩ radialShell o j, b x ∂σ) ≤ escapeRatio^j)
    (hLocal : ∀ j z, z ∈ far ∩ radialShell o j →
      let C := Metric.ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x => (b x)^2) C σ ∧ IntegrableOn (fun x => (q x)^2) C σ ∧
        (∫ x in C, (b x)^2 ∂σ) ≤ (2:ℝ)^20 ∧
        (∫ x in C, (q x)^2 ∂σ) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    IntegrableOn (fun x => b x*Real.log (1+q x)) far σ ∧
    (∫ x in far, b x*Real.log (1+q x) ∂σ) < 2^24 := by
  let S j := far ∩ radialShell o j
  have hs (j : ℕ) : S j ⊆ Metric.ball o (16^(j+1)) := fun _ hx => hx.2.2
  have hp (j : ℕ) := shell_cap_cover o j (hs j)
  choose centers count centerInside cover using hp
  let cap (j : ℕ) (i : ↥(centers j)) := Metric.ball i.val ((1:ℝ)/2^12)
  have hC (j : ℕ) : S j ⊆ ⋃ i : ↥(centers j), cap j i := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (cover j hx)
    obtain ⟨hi, hBall⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z, hi⟩, hBall⟩
  have hLoc (j : ℕ) (i : ↥(centers j)) := hLocal j i.val (centerInside j i.property)
  have hProd j := shell_product_of_cap_cover (cap j) j (hC j)
    (by rw [Fintype.card_coe]; exact count j) hb.aestronglyMeasurable hq hb0 hq0
    (fun i => (hLoc j i).1) (fun i => (hLoc j i).2.1)
    (fun i => (hLoc j i).2.2.1) (fun i => (hLoc j i).2.2.2)
  have hCover : (⋃ j, S j) = far := by
    change (⋃ j, far ∩ radialShell o j) = far
    rw [← inter_iUnion, iUnion_radialShell, inter_eq_left.mpr hRadial]
  have hDisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (radialShell_disjoint o hij).mono inter_subset_right inter_subset_right
  rw [← hCover]
  exact shell_log_moment_sum (fun j => hFar.inter (measurable_radialShell o j)) hDisj
    hb hq hb0 hq0 hMass (fun j => (hProd j).1) (fun j => (hProd j).2)

/-- When the Green-flux surface density is dominated by a probability
exit law, it has finite integral at most one and inherits every
measurable-set escape bound. -/
theorem green_flux_integral_le_exit {X : Type*} [MeasurableSpace X] {σ ν : Measure X}
    [IsProbabilityMeasure ν] {b : X → ℝ} (hb : AEStronglyMeasurable b σ) (hb0 : 0 ≤ᵐ[σ] b)
    (hGreen : σ.withDensity (fun x => ENNReal.ofReal (b x)) ≤ ν) :
    Integrable b σ ∧
      ∀ s : Set X, MeasurableSet s → (∫ x in s, b x ∂σ) ≤ ν.real s := by
  have hMass : (∫⁻ x, ENNReal.ofReal (b x) ∂σ) ≤ 1 := by
    have h := hGreen univ
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
    exact h
  have hInt : Integrable b σ :=
    ⟨hb, (hasFiniteIntegral_iff_ofReal hb0).2 (lt_of_le_of_lt hMass (by norm_num))⟩
  refine ⟨hInt, fun s hs => ?_⟩
  have hEq : (σ.withDensity (fun x => ENNReal.ofReal (b x))).real s = ∫ x in s, b x ∂σ := by
    rw [withDensity_real_apply_eq_integral (hb.aemeasurable.restrict.ennreal_ofReal)
      (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hs.nullMeasurableSet]
    apply integral_congr_ae
    exact (ae_restrict_of_ae hb0).mono fun _ hx => ENNReal.toReal_ofReal hx
  rw [← hEq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hGreen s)

noncomputable def escapeWindow (D : Set (Ambient 3)) (o : Ambient 3) (j : ℕ) : Set (Ambient 3) :=
  D ∩ Metric.ball o ((1/2:ℝ)*16^j)

/-- Iterate the relative survival charge at stopped spheres. The
recurrence is on the mass still in the fluid at the window exit.
Terminal exits in each radial shell are then dominated by this mass. -/
theorem brownian_shell_escape_tail {D : Set (Ambient 3)} (hD : IsOpen D)
    (hFinite : ∀ y : Ambient 3, ∀ᵐ w ∂euclideanWiener 3 y, exitTime D w ≠ ⊤)
    {o p : Ambient 3} (hp : p ∈ D ∩ Metric.ball o (1/2))
    (hStep : ∀ j y, y ∈ frontier (escapeWindow D o j) → y ∈ D →
      harmonicMeasure (escapeWindow D o (j+1)) y D ≤ ENNReal.ofReal escapeRatio) :
    ∀ j, harmonicMeasure D p (radialShell o j) ≤ (ENNReal.ofReal escapeRatio)^j := by
  let U := escapeWindow D o
  let ρ := ENNReal.ofReal escapeRatio
  have hOpen (j : ℕ) : IsOpen (U j) := hD.inter Metric.isOpen_ball
  have hSub (j : ℕ) : U j ⊆ D := inter_subset_left
  have hBound (j : ℕ) : Bornology.IsBounded (U j) :=
    Metric.isBounded_ball.subset inter_subset_right
  have hMono : Monotone U := fun i j hij => inter_subset_inter_right D
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hij) (by norm_num)))
  have hpW : ∀ j, p ∈ U j := fun j => hMono (Nat.zero_le j) (by simpa [U, escapeWindow] using hp)
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ (hFinite p)
  have hSurvive (j : ℕ) : harmonicMeasure (U j) p D ≤ ρ^j := by
    induction j with
    | zero =>
      let : IsProbabilityMeasure (harmonicMeasure (U 0) p) :=
        harmonicMeasure_isProbabilityMeasure (by norm_num) p (hOpen 0) (hBound 0)
      rw [pow_zero]
      exact prob_le_one
    | succ j ih =>
      have hSupport : ∀ᵐ y ∂harmonicMeasure (U j) p, y ∈ frontier (U j) :=
        ae_iff.mpr (harmonicMeasure_frontier_compl (hOpen j) (hpW j))
      rw [harmonicMeasure_nested_apply (by norm_num) p (hOpen j) (hOpen (j+1))
        (hMono (Nat.le_succ j)) (hBound (j+1)) hD.measurableSet]
      calc
        _ ≤ ∫⁻ y, D.indicator (fun _ => ρ) y ∂harmonicMeasure (U j) p := by
          apply lintegral_mono_ae
          filter_upwards [hSupport] with y hy
          by_cases hIn : y ∈ D
          · rw [indicator_of_mem hIn]
            exact hStep j y hy hIn
          · rw [indicator_of_notMem hIn, harmonicMeasure_of_notMem (hOpen (j+1))
              (fun h => hIn (hSub (j+1) h)), Measure.dirac_apply' _ hD.measurableSet,
              indicator_of_notMem hIn]
        _ = ρ*harmonicMeasure (U j) p D := by
          rw [lintegral_indicator hD.measurableSet, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ρ*(ρ^j) := by gcongr
        _ = ρ^(j+1) := (pow_succ' ρ j).symm
  intro j
  cases j with
  | zero => rw [pow_zero]; exact prob_le_one
  | succ j =>
    have hRadius : radialShell o (j+1) ⊆ (Metric.closedBall o ((1/2:ℝ)*16^(j+1)))ᶜ := by
      intro x hx
      have h := hx.1
      change (16:ℝ)^(j+1) ≤ dist x o at h
      change ¬ dist x o ≤ (1/2:ℝ)*16^(j+1)
      have hPos : 0 < (16:ℝ)^(j+1) := by positivity
      linarith only [h, hPos]
    exact (measure_mono hRadius).trans
      ((harmonicMeasure_far_le_local_survival_of_ae_finite hD hFinite (hpW (j+1))).trans
        (hSurvive (j+1)))

theorem shell_mass_of_brownian_tail {σ : Measure (Ambient 3)} {D : Set (Ambient 3)}
    (hD : IsOpen D)
    (hFinite : ∀ y : Ambient 3, ∀ᵐ w ∂euclideanWiener 3 y, exitTime D w ≠ ⊤)
    {o p : Ambient 3} (hp : p ∈ D ∩ Metric.ball o (1/2))
    (hStep : ∀ j y, y ∈ frontier (escapeWindow D o j) → y ∈ D →
      harmonicMeasure (escapeWindow D o (j+1)) y D ≤ ENNReal.ofReal escapeRatio)
    {b : Ambient 3 → ℝ} (hb : AEStronglyMeasurable b σ) (hb0 : 0 ≤ᵐ[σ] b)
    (hGreen : σ.withDensity (fun x => ENNReal.ofReal (b x)) ≤ harmonicMeasure D p)
    {far : Set (Ambient 3)} (hFar : MeasurableSet far) :
    ∀ j, (∫ x in far ∩ radialShell o j, b x ∂σ) ≤ escapeRatio^j := by
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ (hFinite p)
  intro j
  have hM := (green_flux_integral_le_exit hb hb0 hGreen).2 _ (hFar.inter (measurable_radialShell o j))
  have hTail := (measure_mono (inter_subset_right : far ∩ radialShell o j ⊆ radialShell o j)).trans
    (brownian_shell_escape_tail hD hFinite hp hStep j)
  apply hM.trans
  have hReal := ENNReal.toReal_mono (by simp : (ENNReal.ofReal escapeRatio)^j ≠ ∞) hTail
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal escape_pos.le] using hReal

/-- Obtain both inputs of the signed correction directly from the
finite-pole exit-law domination, the local stopped survival charge and
the square flux estimates on caps. -/
theorem brownian_far_log_moment_of_local_caps {σ : Measure (Ambient 3)}
    {D : Set (Ambient 3)} (hD : IsOpen D)
    (hFinite : ∀ y : Ambient 3, ∀ᵐ w ∂euclideanWiener 3 y, exitTime D w ≠ ⊤)
    {o p : Ambient 3} (hp : p ∈ D ∩ Metric.ball o (1/2))
    (hStep : ∀ j y, y ∈ frontier (escapeWindow D o j) → y ∈ D →
      harmonicMeasure (escapeWindow D o (j+1)) y D ≤ ENNReal.ofReal escapeRatio)
    {far : Set (Ambient 3)} (hFar : MeasurableSet far)
    (hRadial : far ⊆ {x | (1/3:ℝ) ≤ dist x o})
    {b q : Ambient 3 → ℝ} (hb : AEStronglyMeasurable b σ) (hq : AEStronglyMeasurable q σ)
    (hb0 : 0 ≤ᵐ[σ] b) (hq0 : 0 ≤ᵐ[σ] q)
    (hGreen : σ.withDensity (fun x => ENNReal.ofReal (b x)) ≤ harmonicMeasure D p)
    (hLocal : ∀ j z, z ∈ far ∩ radialShell o j →
      let C := Metric.ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x => (b x)^2) C σ ∧ IntegrableOn (fun x => (q x)^2) C σ ∧
        (∫ x in C, (b x)^2 ∂σ) ≤ (2:ℝ)^20 ∧
        (∫ x in C, (q x)^2 ∂σ) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    (IntegrableOn b far σ ∧ (∫ x in far, b x ∂σ) ≤ 1) ∧
    IntegrableOn (fun x => b x*Real.log (1+q x)) far σ ∧
    (∫ x in far, b x*Real.log (1+q x) ∂σ) < 2^24 := by
  let : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ (hFinite p)
  obtain ⟨hbI, hbDom⟩ := green_flux_integral_le_exit hb hb0 hGreen
  have hF : (∫ x in far, b x ∂σ) ≤ 1 := (hbDom far hFar).trans
    (by
      change ((harmonicMeasure D p) far).toReal ≤ _
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  exact ⟨⟨hbI.integrableOn, hF⟩,
    far_boundary_log_moment_of_local_caps hFar hRadial hbI hq hb0 hq0
      (shell_mass_of_brownian_tail hD hFinite hp hStep hb hb0 hGreen hFar) hLocal⟩

noncomputable def farIncrementCap : ℝ := (2:ℝ)^29*(ABG4.Certificate.eps:ℝ)

private theorem farIncrementCap_nonneg : 0 ≤ farIncrementCap := by
  unfold farIncrementCap ABG4.Certificate.eps
  positivity

theorem farIncrement_from_profile {M v b : ℝ} (hb : 0 ≤ b)
    (hM : M ≤ (2:ℝ)^13*(ABG4.Certificate.eps:ℝ)) (hV : v ≤ (2:ℝ)^16*M*b) :
    v ≤ farIncrementCap*b := by
  apply hV.trans
  unfold farIncrementCap
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (2:ℝ)^16)).trans_eq (by ring)) hb

private theorem entropy_diff_upper {old new : ℝ} (hOld : 0 ≤ old)
    (hMono : old ≤ new) (hTwo : new ≤ 2*old) :
    fluxEntropy new-fluxEntropy old ≤ (new-old)*(2+Real.log (1+old)) := by
  rcases (hOld.trans hMono).eq_or_lt with h | h
  · have hOld0 : old = 0 := le_antisymm (h ▸ hMono) hOld
    simp [← h, hOld0, fluxEntropy]
  have hUpper := (PhysicalEntropyNear.fluxEntropy_tangent_remainder hOld h).1
  have hLog := Real.log_le_log h
    (show new ≤ 2*(1+old) by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : 1 + old ≠ 0)] at hLog
  have hLog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (new-old)*(1+Real.log new) := by linarith only [hUpper, show
        (1+Real.log new)*(old-new) = -((new-old)*(1+Real.log new)) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hMono)

private theorem entropy_diff_lower_one {old new : ℝ} (hOld : 0 ≤ old)
    (hMono : old ≤ new) (hTwo : new ≤ 2*old) :
    -1 ≤ fluxEntropy new - fluxEntropy old := by
  rcases hOld.eq_or_lt with h | h
  · have hNew0 : new = 0 := le_antisymm (by linarith) (h.symm ▸ hMono)
    rw [← h, hNew0, sub_self]
    norm_num
  have ht := (PhysicalEntropyNear.fluxEntropy_tangent_remainder (h.trans_le hMono).le h).1
  have hT : (new-old)*(1+Real.log old) ≤ fluxEntropy new - fluxEntropy old := by
    rw [mul_comm]
    linarith only [ht]
  by_cases hh : old ≤ 1
  · have hLog := Real.log_nonpos h.le hh
    calc
      _ ≤ old*Real.log old := by
        have ha := (Real.abs_log_mul_self_lt old h hh).le
        rw [mul_comm] at ha
        exact (abs_le.mp ha).1
      _ ≤ (new-old)*Real.log old := mul_le_mul_of_nonpos_right (by linarith) hLog
      _ ≤ (new-old)*(1+Real.log old) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hMono)
      _ ≤ _ := hT
  · exact (by norm_num : (-1:ℝ) ≤ 0).trans
      ((mul_nonneg (sub_nonneg.mpr hMono) (by
        have := Real.log_nonneg (le_of_lt (not_le.mp hh))
        linarith)).trans hT)

private theorem entropy_diff_lower_floor {old new a : ℝ} (ha : 0 < a)
    (hFloor : a ≤ old) (hMono : old ≤ new) :
    -|Real.log a| * (new-old) ≤ fluxEntropy new-fluxEntropy old := by
  have hOld := ha.trans_le hFloor
  have ht := (PhysicalEntropyNear.fluxEntropy_tangent_remainder (hOld.trans_le hMono).le hOld).1
  have hLog := Real.log_le_log ha hFloor
  have hAbs := neg_abs_le (Real.log a)
  calc
    _ ≤ (1+Real.log old)*(new-old) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hMono)
    _ ≤ _ := sub_nonneg.mp ht

/-- The actual far signed entropy is integrable and satisfies the
certificate bound. The Green flux has total mass at most one. The old
flux may be small on a finite-area part, and has a positive lower bound
elsewhere in the physical normalization. -/
theorem far_correction {X : Type*} [MeasurableSpace X] {σ : Measure X} {old new b : X → ℝ}
    (ho : AEStronglyMeasurable old σ) (hn : AEStronglyMeasurable new σ)
    (hb : Integrable b σ) (hb0 : 0 ≤ᵐ[σ] b)
    (hOld : 0 ≤ᵐ[σ] old) (hMono : old ≤ᵐ[σ] new)
    (hTwo : ∀ᵐ x ∂σ, new x ≤ 2*old x)
    (hV : ∀ᵐ x ∂σ, new x-old x ≤ farIncrementCap*b x)
    (hMass : (∫ x, b x ∂σ) ≤ 1)
    (hLog : Integrable (fun x => b x * Real.log (1+old x)) σ)
    (hLogBound : (∫ x, b x * Real.log (1+old x) ∂σ) ≤ (2:ℝ)^24)
    {exceptional : Set X} (hExceptional : MeasurableSet exceptional) (hArea : σ exceptional < ∞)
    {a : ℝ} (ha : 0 < a) (hFloor : ∀ᵐ x ∂σ, x ∉ exceptional → a ≤ old x) :
    Integrable (fun x => fluxEntropy (new x)-fluxEntropy (old x)) σ ∧
    (∫ x, fluxEntropy (new x)-fluxEntropy (old x) ∂σ) ≤
      (ABG4.PhysicalEntropyNear.farCost:ℝ) := by
  let f := fun x => fluxEntropy (new x)-fluxEntropy (old x)
  let g := fun x => farIncrementCap*(2*b x + b x*Real.log (1+old x))
  let u := fun x => (exceptional.indicator (fun _ => (1:ℝ))) x + (|Real.log a| * farIncrementCap)*b x
  have hG : Integrable g σ := ((hb.const_mul 2).add hLog).const_mul _
  have hEI : Integrable (exceptional.indicator (fun _ => (1:ℝ))) σ := by
    rw [integrable_indicator_iff hExceptional]
    exact integrableOn_const hArea.ne
  have hU : Integrable u σ := hEI.add (hb.const_mul _)
  have hUp : f ≤ᵐ[σ] g := by
    filter_upwards [hOld, hMono, hTwo, hV] with x hOld hMono hTwo hV
    change 0 ≤ old x at hOld
    have hPos : 0 ≤ 2+Real.log (1+old x) :=
      add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    exact (entropy_diff_upper hOld hMono hTwo).trans
      ((mul_le_mul_of_nonneg_right hV hPos).trans_eq (by dsimp [g]; ring))
  have hLow : ∀ᵐ x ∂σ, -u x ≤ f x := by
    filter_upwards [hOld, hMono, hTwo, hV, hb0, hFloor] with x hOld hMono hTwo hV hb0 hFloor
    have hPos : 0 ≤ (|Real.log a| * farIncrementCap)*b x :=
      mul_nonneg (mul_nonneg (abs_nonneg _) farIncrementCap_nonneg) hb0
    by_cases hx : x ∈ exceptional
    · apply le_trans _ (entropy_diff_lower_one hOld hMono hTwo)
      dsimp [u]
      rw [indicator_of_mem hx]
      linarith
    · apply le_trans _ (entropy_diff_lower_floor ha (hFloor hx) hMono)
      dsimp [u]
      rw [indicator_of_notMem hx, zero_add, mul_assoc]
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
  have hFMeas : AEStronglyMeasurable f σ := by
    unfold f fluxEntropy
    exact (hn.mul (Real.measurable_log.comp_aemeasurable hn.aemeasurable).aestronglyMeasurable).sub
      (ho.mul (Real.measurable_log.comp_aemeasurable ho.aemeasurable).aestronglyMeasurable)
  have hF : Integrable f σ := by
    apply (hU.add hG).mono' hFMeas
    filter_upwards [hUp, hLow, hb0, hOld] with x hUp hLow hb0 hOld
    have hu : 0 ≤ u x := by
      dsimp [u]
      exact add_nonneg (indicator_nonneg (s := exceptional) (f := fun _ => (1:ℝ))
          (fun _ _ => zero_le_one) x)
        (mul_nonneg (mul_nonneg (abs_nonneg _) farIncrementCap_nonneg) hb0)
    have hg : 0 ≤ g x := by
      change 0 ≤ old x at hOld
      exact mul_nonneg farIncrementCap_nonneg (add_nonneg (mul_nonneg (by norm_num) hb0)
        (mul_nonneg hb0 (Real.log_nonneg (by linarith))))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by change -(u x+g x) ≤ f x; linarith,
      by change f x ≤ u x+g x; linarith⟩
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x, g x ∂σ := integral_mono_ae hF hG hUp
    _ = farIncrementCap * (2*(∫ x, b x ∂σ)+(∫ x, b x*Real.log (1+old x) ∂σ)) := by
      unfold g
      rw [integral_const_mul, integral_add (hb.const_mul 2) hLog, integral_const_mul]
    _ ≤ farIncrementCap*(2+2^24) :=
      mul_le_mul_of_nonneg_left (by linarith only [hMass, hLogBound]) farIncrementCap_nonneg
    _ = (ABG4.PhysicalEntropyNear.farCost:ℝ) := by
      unfold ABG4.PhysicalEntropyNear.farCost farIncrementCap
      push_cast
      rfl

end FarEntropy

end ABG4.PhysicalEntropyFar
