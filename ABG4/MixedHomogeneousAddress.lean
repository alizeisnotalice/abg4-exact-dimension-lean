module

public import ABG4.MixedShiftedPower
public import ABG5.StationaryAddress
public import ABG5.InformationRate

@[expose] public section

namespace ABG4.MixedHomogeneousAddress

open Filter Function Harmonic MeasureTheory MixedLongRunTransfer OrganizedSites PhysicalStage Set
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

local instance labelMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Label count) := ⊤
local instance labelMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Label count) := ⟨fun _ => trivial⟩
local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

section Coding

variable {count : ℕ → ℕ} {R : Rules count} {L : Layout R}

def defaultLetter (R : Rules count) : Label count := (R.noTerminal [] Valid.root).choose

/-- The n-th letter of the genuine physical code is its one-letter
word after the depth-n prefix. -/
def stream (A : PhysicalAddressCode L) (z : Ambient 3) (n : ℕ) : Label count :=
  (A.word n 1 z).headD (defaultLetter R)

theorem measurable_stream (A : PhysicalAddressCode L) : Measurable (stream A) :=
  measurable_pi_iff.mpr fun n =>
    (measurable_of_countable (fun w : Word count => w.headD (defaultLetter R))).comp
      (A.measurable_word n 1)

theorem word_one_eq_stream (A : PhysicalAddressCode L) (z : Ambient 3) (n : ℕ) :
    A.word n 1 z = [stream A z n] := by
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (A.word_length n 1 z)
  rw [stream,ha]
  rfl

theorem word_eq_ofFn_stream (A : PhysicalAddressCode L) (z : Ambient 3) (n k : ℕ) :
    A.word n k z = List.ofFn (fun j : Fin k => stream A z (n+j)) := by
  induction k with
  | zero => exact List.length_eq_zero_iff.mp (A.word_length n 0 z)
  | succ k ih =>
    have h₁ := A.append_word n k z
    have h₂ := A.append_word (n+k) 1 z
    have h₃ := A.append_word n (k+1) z
    rw [← h₁, word_one_eq_stream, List.append_assoc, Nat.add_assoc, ← h₃] at h₂
    have h := List.append_cancel_left h₂
    simpa only [List.ofFn_succ', Fin.val_castSucc, Fin.val_last, ← ih, List.concat_eq_append] using h.symm

theorem stream_of_word_chart (A : PhysicalAddressCode L) {R' : Rules count} {L' : Layout R'}
    (A' : PhysicalAddressCode L') {z y : Ambient 3} {n : ℕ}
    (h : ∀ k, A.word n k z = A'.word 0 k y) :
    ABG5.addressShift n (stream A z) = stream A' y := by
  funext j
  have he := h (j+1)
  rw [word_eq_ofFn_stream, word_eq_ofFn_stream, List.ofFn_inj] at he
  simpa only [ABG5.addressShift, Nat.zero_add] using congrFun he ⟨j,Nat.lt_succ_self j⟩

end Coding

variable {t : Ambient 2 → ℝ}

def seedAddressLaw (B : PhysicalMixedLayout.GeneratorBounds t) (label : Bool) :
    Measure (ℕ → Label (Alphabet t)) :=
  (homogeneousExperiment B label).law.map (stream (homogeneousExperiment B label).code)

instance seedAddressLaw_isProbability (B : PhysicalMixedLayout.GeneratorBounds t) (label : Bool) :
    IsProbabilityMeasure (seedAddressLaw B label) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_stream _).aemeasurable).mpr inferInstance

theorem seedAddressLaw_observed_cylinder (B : PhysicalMixedLayout.GeneratorBounds t) (label : Bool)
    (n : ℕ) (z : Ambient 3) :
    let E := homogeneousExperiment B label
    (seedAddressLaw B label).real (ABG5.addressCylinder (ABG5.addressPrefix n (stream E.code z))) =
      (E.wordLaw n).real {E.code.word 0 n z} := by
  intro E
  have hm : MeasurableSet (ABG5.addressCylinder (ABG5.addressPrefix n (stream E.code z))) :=
    (ABG5.addressFiltration (ι := Label (Alphabet t))).le n _
      (ABG5.measurableSet_addressCylinder _)
  rw [seedAddressLaw, map_measureReal_apply (measurable_stream _) hm]
  rw [PhysicalRootWordExperiment.wordLaw, map_measureReal_apply
    (E.code.measurable_word 0 n) (measurableSet_singleton _)]
  congr 1
  ext x
  simp only [mem_preimage, mem_singleton_iff, ABG5.addressCylinder]
  rw [word_eq_ofFn_stream, word_eq_ofFn_stream, List.ofFn_inj]
  simp only [Nat.zero_add]
  rfl

/-- The first-letter width score along the true physical stream adds up
to the observed log-width of the whole word. -/
theorem wordWidth_eq_birkhoff (B : PhysicalMixedLayout.GeneratorBounds t) (label : Bool)
    (n : ℕ) (z : Ambient 3) :
    let E := homogeneousExperiment B label
    let g (letters : ℕ → Label (Alphabet t)) := ((letters 0).1+1 : ℕ) * Real.log 8
    PhysicalAddressCode.wordWidth n (E.code.word 0 n z) =
      birkhoffAverage ℝ (ABG5.addressShift 1) g n (stream E.code z) := by
  intro E g
  have hsum : ∀ n, (level (E.code.word 0 n z) : ℝ)*Real.log 8 =
      birkhoffSum (ABG5.addressShift 1) g n (stream E.code z) := by
    intro k
    induction k with
    | zero => simp [word_eq_ofFn_stream, birkhoffSum]
    | succ k ih =>
      simp only [word_eq_ofFn_stream, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      rw [level_append, level_singleton, Nat.cast_add,
        add_mul, ← word_eq_ofFn_stream, ih]
      simp only [birkhoffSum, Finset.sum_range_succ]
      simp [g, ← ABG5.addressShift_eq_iterate, ABG5.addressShift]
  rw [PhysicalAddressCode.wordWidth, birkhoffAverage, hsum, smul_eq_mul, inv_mul_eq_div]

/-- This step isolates the ergodic information and width lifts for the
actual normalized homogeneous seed experiment. -/
theorem seed_rates_of_stationary (B : PhysicalMixedLayout.GeneratorBounds t) (label : Bool)
    {ν : Measure (ℕ → Label (Alphabet t))} [IsProbabilityMeasure ν]
    (hErg : Ergodic (ABG5.addressShift 1) ν)
    (hTo : seedAddressLaw B label ≪ ν) (hFrom : ν ≪ seedAddressLaw B label)
    (hEntropy : Summable fun b : Label (Alphabet t) => Real.negMulLog (ν.real {x | x 0 = b}))
    (hWidth : Integrable (fun letters : ℕ → Label (Alphabet t) =>
      ((letters 0).1+1 : ℕ) * Real.log 8) ν) :
    let E := homogeneousExperiment B label
    let h := ∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν
    let χ := ∫ (letters : ℕ → Label (Alphabet t)), ((letters 0).1+1 : ℕ) * Real.log 8 ∂ν
    0 < χ ∧ ∀ᵐ z ∂E.law,
      Tendsto (fun k => blockInformation (E.wordLaw k) k (E.code.word 0 k z)) atTop (𝓝 h) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k (E.code.word 0 k z)) atTop (𝓝 χ) := by
  intro E h χ
  let root := seedAddressLaw B label
  let g (letters : ℕ → Label (Alphabet t)) := ((letters 0).1+1 : ℕ) * Real.log 8
  have hχ : 0 < χ := by
    have hl : 0 < Real.log (8:ℝ) := Real.log_pos (by norm_num)
    have hle : Real.log 8 ≤ χ := by
      have hi := integral_mono (integrable_const (Real.log 8)) hWidth
        (fun x => show Real.log 8 ≤ (↑((x 0).1+1):ℝ)*Real.log 8 from
          le_mul_of_one_le_left hl.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _) ))
      simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hi
    exact hl.trans_le hle
  refine ⟨hχ,?_⟩
  have hInfoRoot : ∀ᵐ x ∂root,
      Tendsto (fun k => ABG5.addressInformation root k x / (k:ℝ)) atTop (𝓝 h) := by
    have hνInfo := ABG5.tendsto_addressInformation_of_finite_entropy ν hErg hEntropy
    filter_upwards [ABG5.tendsto_addressCylinder_information_sub root ν hTo hFrom,
      hTo.ae_le hνInfo] with x hDiff hI
    change Tendsto (fun k => ABG5.addressInformation root k x / (k:ℝ) -
      ABG5.addressInformation ν k x / (k:ℝ)) atTop (𝓝 0) at hDiff
    simpa only [sub_add_cancel,zero_add] using hDiff.add hI
  have hWidthRoot : ∀ᵐ x ∂root, Tendsto (fun n => birkhoffAverage ℝ (ABG5.addressShift 1) g n x)
      atTop (𝓝 χ) :=
    hTo.ae_le (Harmonic.ae_tendsto_birkhoffAverage_integral hErg hWidth)
  have hInfo := ae_of_ae_map (measurable_stream E.code).aemeasurable hInfoRoot
  have hWidth' := ae_of_ae_map (measurable_stream E.code).aemeasurable hWidthRoot
  filter_upwards [hInfo,hWidth'] with z hz hz'
  constructor
  · convert hz using 1
    funext n
    rw [blockInformation, ABG5.addressInformation, seedAddressLaw_observed_cylinder]
  · convert hz' using 1
    funext n
    exact wordWidth_eq_birkhoff B label n z

/-- The log-width of one physical letter. -/
def letterLogWidth {count : ℕ → ℕ} (b : Label count) : ℝ :=
  ((b.1+1 : ℕ) : ℝ) * Real.log 8

private theorem futureLaw_at_zero {ι : Type*} [MeasurableSpace ι]
    (ν : Measure (ℕ → ι)) [IsProbabilityMeasure ν] (w : Fin 0 → ι) :
    ABG5.addressFutureLaw ν w = ν := by
  have hC : ABG5.addressCylinder w = univ := by
    ext x
    simp only [ABG5.addressCylinder,mem_preimage,mem_singleton_iff,mem_univ,iff_true]
    funext i
    exact Fin.elim0 i
  rw [ABG5.addressFutureLaw,hC,measure_univ,inv_one,one_smul,
    Measure.restrict_univ, ABG5.addressShift_eq_iterate, Function.iterate_zero, Measure.map_id]

/-- Exponential width tails and a linear bound for the genuine root's
one-letter information provide the two stationary moment conditions. -/
theorem seed_stationary_from_power_and_root_envelopes (B : PhysicalMixedLayout.GeneratorBounds t)
    (label : Bool) {C θ Cw β L : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ)
    (hCw : 0 ≤ Cw) (hβ : 0 < β) (hL : 0 ≤ L)
    (hPow : ABG5.AddressPowerComparison (seedAddressLaw B label) (seedAddressLaw B label) C θ)
    (hTail : ∀ u > 0, (seedAddressLaw B label) {x | u < letterLogWidth (x 0)} ≤
      ENNReal.ofReal (Cw*Real.exp (-β*u)))
    (hEnvelope : ∀ b : Label (Alphabet t), 0 < (seedAddressLaw B label).real {x | x 0 = b} →
      -Real.log ((seedAddressLaw B label).real {x | x 0 = b}) ≤ L*(1+letterLogWidth b)) :
    ∃ ν : Measure (ℕ → Label (Alphabet t)), IsProbabilityMeasure ν ∧
      Ergodic (ABG5.addressShift 1) ν ∧
      ν ≪ seedAddressLaw B label ∧ seedAddressLaw B label ≪ ν ∧
      Integrable (fun x => letterLogWidth (x 0)) ν ∧
      Summable (fun b => Real.negMulLog (ν.real {x | x 0 = b})) := by
  let root := seedAddressLaw B label
  obtain ⟨ν,hν,hErg,hνPower,hFrom,hTo⟩ :=
    ABG5.exists_ergodic_addressLaw_of_powerComparison root (zero_lt_one.trans_le hC) hθ hPow
  let _ := hν
  let w : Fin 0 → Label (Alphabet t) := Fin.elim0
  have hW : ν (ABG5.addressCylinder w) ≠ 0 := by
    have hp := ABG5.addressFutureLaw_real_apply ν w MeasurableSet.univ
    rw [futureLaw_at_zero] at hp
    have hw : ABG5.addressCylinder w = univ := by
      ext x
      simp only [ABG5.addressCylinder,mem_preimage,mem_singleton_iff,mem_univ,iff_true]
      funext i
      exact Fin.elim0 i
    rw [hw,measure_univ]
    exact one_ne_zero
  have hp (A : Set (ℕ → Label (Alphabet t))) (hA : MeasurableSet A) :
      ν.real A ≤ C*(root.real A)^θ ∧ root.real A ≤ C*(ν.real A)^θ := by
    have hh := hνPower 0 w hW A hA
    rw [futureLaw_at_zero] at hh
    exact hh
  let g (x : ℕ → Label (Alphabet t)) := letterLogWidth (x 0)
  have hg : Measurable g := (measurable_of_countable (letterLogWidth (count := Alphabet t))).comp
    (measurable_pi_apply 0)
  have hg0 (x : ℕ → Label (Alphabet t)) : 0 ≤ g x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hνTail (u : ℝ) (hu : 0 < u) :
      ν {x | u < g x} ≤ ENNReal.ofReal ((C*Cw^θ)*Real.exp (-(β*θ)*u)) := by
    let A := {x | u < g x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hg
    have hRoot : root.real A ≤ Cw*Real.exp (-β*u) := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hCw (Real.exp_nonneg _))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail u hu)
    have hp' := (hp A hA).1
    have hMono := Real.rpow_le_rpow ENNReal.toReal_nonneg hRoot hθ.le
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν A)]
    apply ENNReal.ofReal_le_ofReal
    refine hp'.trans ((mul_le_mul_of_nonneg_left hMono (zero_le_one.trans hC)).trans_eq ?_)
    rw [Real.mul_rpow hCw (Real.exp_nonneg _), ← Real.exp_mul, ← mul_assoc]
    rw [show (-β*u)*θ = -(β*θ)*u by ring]
  have hIntG : Integrable g ν :=
    ((second_moment_of_exponential_tail ν hg.aemeasurable (ae_of_all _ hg0)
      (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hCw _)) (mul_pos hβ hθ) hνTail).1
      |>.integrable (by norm_num))
  let f (b : Label (Alphabet t)) := -Real.log (ν.real {x | x 0 = b})
  let ev (x : ℕ → Label (Alphabet t)) := x 0
  have hEval : Measurable ev := measurable_pi_apply 0
  have hf : Measurable f := measurable_of_countable f
  have hIntegrable : Integrable (f ∘ ev) ν := by
    let U (x : ℕ → Label (Alphabet t)) := (Real.log C + L*(1+g x))/θ
    have hU : Integrable U ν :=
      ((integrable_const _).add (((integrable_const _).add hIntG).const_mul L)).div_const θ
    apply hU.mono' (hf.comp hEval).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    let A := {y : ℕ → Label (Alphabet t) | y 0 = x 0}
    have hA : MeasurableSet A := hEval (measurableSet_singleton _)
    have hBound : ν.real A ≤ 1 := by
      simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (show ν A ≤ 1 from prob_le_one)
    have hInfo0 : 0 ≤ f (ev x) := neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hBound)
    rw [Function.comp_apply, Real.norm_of_nonneg hInfo0]
    by_cases hPos : 0 < ν.real A
    · have hrPos : 0 < root.real A := by
        apply ENNReal.toReal_pos _ (measure_ne_top _ _)
        intro hz
        exact hPos.ne' ((measureReal_eq_zero_iff (measure_ne_top ν A)).mpr (hFrom hz))
      have hh := Real.log_le_log hrPos (hp A hA).2
      rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (Real.rpow_pos_of_pos hPos _).ne',
        Real.log_rpow hPos] at hh
      have hE := hEnvelope (ev x) hrPos
      apply (le_div_iff₀ hθ).mpr
      change (-Real.log (ν.real A))*θ ≤ Real.log C+L*(1+g x)
      nlinarith only [hh,hE]
    · have hh : ν.real A = 0 := le_antisymm (le_of_not_gt hPos) ENNReal.toReal_nonneg
      change -Real.log (ν.real A) ≤ U x
      rw [hh, Real.log_zero, neg_zero]
      exact div_nonneg (add_nonneg (Real.log_nonneg hC) (mul_nonneg hL (by linarith [hg0 x]))) hθ.le
  let P := ν.map ev
  have hP : Integrable f P :=
    (integrable_map_measure hf.aestronglyMeasurable hEval.aemeasurable).mpr hIntegrable
  have hPSum : Integrable f (Measure.sum (fun b => P {b} • Measure.dirac b)) := by
    rw [Measure.sum_smul_dirac]
    exact hP
  have hSum := (hasSum_integral_measure hPSum).summable
  refine ⟨ν,hν,hErg,hFrom,hTo,hIntG,?_⟩
  convert hSum using 1
  funext b
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def,
    show P.real {b} = ν.real {x | x 0 = b} from map_measureReal_apply hEval (measurableSet_singleton _),
    Real.negMulLog_def]
  ring

end
end ABG4.MixedHomogeneousAddress
