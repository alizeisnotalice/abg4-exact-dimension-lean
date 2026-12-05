module

public import ABG4.RellichSmooth
public import Harmonic.OutwardPotential
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Identification of the Rellich gradient trace on an affine face

The Green pairing uses the outward conormal in projected area. Smooth scalar
boundary tests separate locally integrable traces on each projected open face.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- Pairing with the two graph tangent vectors and the outward area conormal,
respectively. The conormal is the unit normal multiplied by the graph Jacobian. -/
def graphTracePairing (p₁ p₂ : ℝ) (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![g 0 + p₁ * g 2, g 1 + p₂ * g 2, p₁ * g 0 + p₂ * g 1 - g 2]

/-- The two graph tangents and outward conormal span Cartesian space for every slope. -/
theorem graphTracePairing_injective (p₁ p₂ : ℝ) : Function.Injective (graphTracePairing p₁ p₂) := by
  intro g h heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  change g 0 + p₁ * g 2 = h 0 + p₁ * h 2 at h0
  change g 1 + p₂ * g 2 = h 1 + p₂ * h 2 at h1
  change p₁ * g 0 + p₂ * g 1 - g 2 = p₁ * h 0 + p₂ * h 1 - h 2 at h2
  have hz : g 2 = h 2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1 + p₁^2 + p₂^2) * (g 2 - h 2) = 0 by
      linear_combination p₁ * h0 + p₂ * h1 - h2)).resolve_left
    positivity
  have hx : g 0 = h 0 := by rw [hz] at h0; exact add_right_cancel h0
  have hy : g 1 = h 1 := by rw [hz] at h1; exact add_right_cancel h1
  funext i
  fin_cases i <;> assumption

/-- Smooth compactly supported tests determine the vector on an open projected
face. Local integrability suffices, so no global regularity across edges is used. -/
theorem ae_eq_graphTrace_of_testPairings {μ : Measure Phase} [IsLocallyFiniteMeasure μ]
    {U : Set Phase} (hU : IsOpen U) (p₁ p₂ : ℝ) {g h : Phase → Fin 3 → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (fun p ↦ graphTracePairing p₁ p₂ (g p) i) U μ)
    (hh : ∀ i, LocallyIntegrableOn (fun p ↦ graphTracePairing p₁ p₂ (h p) i) U μ)
    (hTest : ∀ i (φ : Phase → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p, φ p * graphTracePairing p₁ p₂ (g p) i ∂μ) =
        ∫ p, φ p * graphTracePairing p₁ p₂ (h p) i ∂μ) :
    ∀ᵐ p ∂μ, p ∈ U → g p = h p := by
  have hScalar (i : Fin 3) : ∀ᵐ p ∂μ, p ∈ U →
      graphTracePairing p₁ p₂ (g p) i = graphTracePairing p₁ p₂ (h p) i := by
    let f := fun p ↦ graphTracePairing p₁ p₂ (g p) i - graphTracePairing p₁ p₂ (h p) i
    have hf : LocallyIntegrableOn f U μ := (hg i).sub (hh i)
    have hf0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf ?_
    · filter_upwards [hf0] with p hp hpU
      exact sub_eq_zero.mp (hp hpU)
    · intro φ hφ hφc hφU
      have hInt (k : Phase → ℝ) (hk : LocallyIntegrableOn k U μ) :
          Integrable (fun p ↦ φ p * k p) μ := by
        have hKi := hk.integrableOn_compact_subset hφU hφc
        have hPd : ContinuousOn φ (tsupport φ) := hφ.continuous.continuousOn
        have hi := hKi.mul_continuousOn hPd hφc
        rw [← integrable_indicator_iff hφc.measurableSet] at hi
        refine hi.congr (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ tsupport φ
        · simp [indicator_of_mem hp, mul_comm]
        · have hφp : φ p = 0 := image_eq_zero_of_notMem_tsupport hp
          simp [indicator_of_notMem hp, hφp]
      change (∫ p, φ p * (_ - _) ∂μ) = 0
      simp_rw [mul_sub]
      rw [integral_sub (hInt _ (hg i)) (hInt _ (hh i)), hTest i φ hφ hφc hφU, sub_self]
  filter_upwards [hScalar 0, hScalar 1, hScalar 2] with p hp₀ hp₁ hp₂ hpU
  apply graphTracePairing_injective p₁ p₂
  funext i
  fin_cases i
  · exact hp₀ hpU
  · exact hp₁ hpU
  · exact hp₂ hpU

/-- Classical Cartesian gradient along the graph of `P` for a differentiable
continuation from the physical side. -/
def classicalGraphTrace (P : Phase → ℝ) (v : Phase × ℝ → ℝ) (p : Phase) : Fin 3 → ℝ :=
  fun i ↦ cartPartial v i (p, P p)

/-- The tangential rows are the two horizontal derivatives of the graph trace. -/
theorem classicalGraphTrace_tangential {P : Phase → ℝ} {v : Phase × ℝ → ℝ}
    (hP : Differentiable ℝ P) (hv : Differentiable ℝ v) (p : Phase) :
    let a := fderiv ℝ P p (1, 0)
    let b := fderiv ℝ P p (0, 1)
    let G := rellichGraphTrace P v
    graphTracePairing a b (classicalGraphTrace P v p) 0 = fderiv ℝ G p (1, 0) ∧
    graphTracePairing a b (classicalGraphTrace P v p) 1 = fderiv ℝ G p (0, 1) := by
  dsimp only
  constructor
  · rw [rellichGraphTrace_deriv hP hv]
    rfl
  · rw [rellichGraphTrace_deriv hP hv]
    rfl


/-- Volume pairing in Green's formula for the correction and an extended test. -/
def rellichGreenVolume (v ψ : Phase × ℝ → ℝ) (w : Phase × ℝ) : ℝ :=
  ψ w * cartLaplacian v w + ∑ i : Fin 3, cartPartial ψ i w * cartPartial v i w

/-- The classical Green identity for a smooth continuation on a chart cap.
The signed boundary term is the outward conormal against projected area. -/
theorem classicalGraphTrace_green {L M : ℝ} {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hTop : ∀ p ∈ rellichSquare L, P p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p, M) = 0)
    (hψx : ∀ y z, ψ ((L, y), z) = 0 ∧ ψ ((0, y), z) = 0)
    (hψy : ∀ x z, ψ ((x, L), z) = 0 ∧ ψ ((x, 0), z) = 0) :
    (∫ w in rellichGraphCap P L M, rellichGreenVolume v ψ w) =
      ∫ p in rellichSquare L, ψ (p, P p) *
        graphTracePairing (fderiv ℝ P p (1, 0)) (fderiv ℝ P p (0, 1))
          (classicalGraphTrace P v p) 2 := by
  let F (i : Fin 3) : Phase × ℝ → ℝ := ψ * cartPartial v i
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  have hF (i : Fin 3) : ContDiff ℝ 1 (F i) := hψ.mul (cartPartial_contDiff hv' i)
  have hDiv (w : Phase × ℝ) : rellichGreenVolume v ψ w =
      cartPartial (F 0) 0 w + cartPartial (F 1) 1 w + cartPartial (F 2) 2 w := by
    have hProd (i : Fin 3) : cartPartial (F i) i w =
        cartPartial ψ i w * cartPartial v i w + ψ w * cartPartial (cartPartial v i) i w := by
      change fderiv ℝ (ψ * cartPartial v i) w (cartAxis i) = _
      rw [fderiv_mul (hψ.differentiable one_ne_zero w)
        ((cartPartial_contDiff hv' i).differentiable one_ne_zero w)]
      simp [cartPartial, mul_comm, add_comm]
    simp only [rellichGreenVolume, cartLaplacian, Fin.sum_univ_three, hProd]
    ring
  have hFsum : Continuous (rellichGreenVolume v ψ) := by
    rw [funext hDiv]
    have hFd (i : Fin 3) : Continuous (cartPartial (F i) i) :=
      (cartPartial_contDiff (n := 0) (by simpa using hF i) i).continuous
    exact ((hFd 0).add (hFd 1)).add (hFd 2)
  have hDx (y z : ℝ) : F 0 ((L, y), z) = 0 ∧ F 0 ((0, y), z) = 0 := by
    simp [F, (hψx y z).1, (hψx y z).2]
  have hDy (x z : ℝ) : F 1 ((x, L), z) = 0 ∧ F 1 ((x, 0), z) = 0 := by
    simp [F, (hψy x z).1, (hψy x z).2]
  have hGreen := cappedGraphDivergence_integral_eq_flux L M hL hP (hF 0) (hF 1) (hF 2) hDx hDy
  change (∫ p in rellichSquare L, ∫ z in P p..M,
    cartPartial (F 0) 0 (p, z) + cartPartial (F 1) 1 (p, z) + cartPartial (F 2) 2 (p, z)) =
      (∫ p in rellichSquare L, F 2 (p, M)) - (∫ p in rellichSquare L, _) at hGreen
  have hZero : (∫ p in rellichSquare L, F 2 (p, M)) = 0 := by
    have hS : MeasurableSet (rellichSquare L) := measurableSet_Icc
    rw [setIntegral_congr_fun hS (g := fun _ ↦ 0) (fun p hp ↦ by
      simp [F, hψTop p hp]), integral_zero]
  rw [integral_rellichGraphCap_eq_iterated hP.continuous L M hTop hFsum]
  simp_rw [hDiv]
  rw [hGreen, hZero, zero_sub, ← integral_neg]
  have hS : MeasurableSet (rellichSquare L) := measurableSet_Icc
  apply setIntegral_congr_fun hS
  intro p _
  change -(ψ (p, P p) * cartPartial v 2 (p, P p) - _ - _) =
    ψ (p, P p) * (fderiv ℝ P p (1, 0) * cartPartial v 0 (p, P p) +
      fderiv ℝ P p (0, 1) * cartPartial v 1 (p, P p) - cartPartial v 2 (p, P p))
  simp only [F, Pi.mul_apply]
  ring


/-- A fixed lift of a boundary test, cut off in the vertical distance to the graph. -/
def rellichFaceTest (P : Phase → ℝ) (φ : Phase → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (w : Phase × ℝ) : ℝ :=
  φ w.1 * (⟨δ / 4, δ / 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ)) (w.2 - P w.1)

private theorem rellichFaceTest_contDiff {P φ : Phase → ℝ} (hP : ContDiff ℝ 1 P)
    (hφ : ContDiff ℝ 1 φ) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (rellichFaceTest P φ hδ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  exact (hφ.comp contDiff_fst).mul (b.contDiff.comp (contDiff_snd.sub (hP.comp contDiff_fst)))

private theorem rellichFaceTest_bottom (P φ : Phase → ℝ) {δ : ℝ} (hδ : 0 < δ) (p : Phase) :
    rellichFaceTest P φ hδ (p, P p) = φ p := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  change φ p * b (P p - P p) = φ p
  rw [sub_self, hb, mul_one]

/-- Identification on a single affine-face chart after the limiting Green and
trace pairings have been obtained. The weak Green pairing uses the explicit
lift `rellichFaceTest`. The pointwise slope assumptions hold on the open face. -/
theorem ae_eq_classicalGraphTrace_of_green {L M δ : ℝ} {P G : Phase → ℝ}
    {v : Phase × ℝ → ℝ} {U : Set Phase} {g : Phase → Fin 3 → ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v)
    (hTop : ∀ p ∈ rellichSquare L, P p + δ ≤ M)
    (hU : IsOpen U)
    (hInside : ∀ p ∈ U, 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < L)
    (p₁ p₂ : ℝ)
    (hSlope : ∀ p ∈ U, fderiv ℝ P p (1, 0) = p₁ ∧ fderiv ℝ P p (0, 1) = p₂)
    (hData : EqOn (rellichGraphTrace P v) G U)
    (hg : ∀ i, LocallyIntegrableOn (fun p ↦ graphTracePairing p₁ p₂ (g p) i) U volume)
    (hTan : ∀ i : Fin 3, i ≠ 2 → ∀ φ : Phase → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p, φ p * graphTracePairing p₁ p₂ (g p) i) =
        ∫ p, φ p * fderiv ℝ G p (if i = 0 then (1, 0) else (0, 1)))
    (hGreen : ∀ φ : Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p, φ p * graphTracePairing p₁ p₂ (g p) 2) =
        ∫ w in rellichGraphCap P L M, rellichGreenVolume v (rellichFaceTest P φ hδ) w) :
    ∀ᵐ p ∂(volume : Measure Phase), p ∈ U → g p = classicalGraphTrace P v p := by
  have hv' : ContDiff ℝ (0 + 1) v := hv.of_le (by norm_num)
  have hC (i : Fin 3) : Continuous (fun p ↦ classicalGraphTrace P v p i) :=
    (cartPartial_contDiff hv' i).continuous.comp (continuous_id.prodMk hP.continuous)
  have hClass (i : Fin 3) : Continuous (fun p ↦ graphTracePairing p₁ p₂ (classicalGraphTrace P v p) i) := by
    fin_cases i
    · exact (hC 0).add (continuous_const.mul (hC 2))
    · exact (hC 1).add (continuous_const.mul (hC 2))
    · exact ((continuous_const.mul (hC 0)).add (continuous_const.mul (hC 1))).sub (hC 2)
  apply ae_eq_graphTrace_of_testPairings hU p₁ p₂ hg
    (fun i ↦ (hClass i).locallyIntegrable.locallyIntegrableOn U)
  intro i φ hφ hφc hφU
  have hZero (p : Phase) (hp : p ∉ U) : φ p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hφU h))
  have hT (p : Phase) := classicalGraphTrace_tangential
    (hP.differentiable one_ne_zero) (hv.differentiable (by norm_num)) p
  have hD (p : Phase) (hp : p ∈ U) : fderiv ℝ (rellichGraphTrace P v) p = fderiv ℝ G p :=
    (hData.eventuallyEq_of_mem (hU.mem_nhds hp)).fderiv_eq
  by_cases hi : i = 2
  · subst i
    let ψ := rellichFaceTest P φ hδ
    have hψ : ContDiff ℝ 1 ψ := rellichFaceTest_contDiff hP (hφ.of_le (by simp)) hδ
    have hψTop (p : Phase) (hp : p ∈ rellichSquare L) : ψ (p, M) = 0 := by
      let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
      have hb : b (M - P p) = 0 := by
        apply b.zero_of_le_dist
        change δ / 2 ≤ dist (M - P p) 0
        have hgap := hTop p hp
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
        linarith
      change φ p * b (M - P p) = 0
      rw [hb, mul_zero]
    have hψx (y z : ℝ) : ψ ((L, y), z) = 0 ∧ ψ ((0, y), z) = 0 := by
      unfold ψ rellichFaceTest
      rw [hZero _ (fun h ↦ lt_irrefl L (hInside _ h).2.1),
        hZero _ (fun h ↦ lt_irrefl 0 (hInside _ h).1), zero_mul, zero_mul]
      exact ⟨rfl, rfl⟩
    have hψy (x z : ℝ) : ψ ((x, L), z) = 0 ∧ ψ ((x, 0), z) = 0 := by
      unfold ψ rellichFaceTest
      rw [hZero _ (fun h ↦ lt_irrefl L (hInside _ h).2.2.2),
        hZero _ (fun h ↦ lt_irrefl 0 (hInside _ h).2.2.1), zero_mul, zero_mul]
      exact ⟨rfl, rfl⟩
    rw [hGreen φ hφ hφc hφU,
      classicalGraphTrace_green hL hP hv hψ (fun p hp ↦ by linarith [hTop p hp]) hψTop hψx hψy]
    have hSq : ∀ p ∈ U, p ∈ rellichSquare L := by
      intro p hp
      obtain ⟨hx, hx', hy, hy'⟩ := hInside p hp
      exact ⟨⟨hx.le, hy.le⟩, ⟨hx'.le, hy'.le⟩⟩
    simp_rw [show ∀ p, ψ (p, P p) = φ p from rellichFaceTest_bottom P φ hδ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      rw [hZero p (fun h ↦ hp (hSq p h)), zero_mul])]
    apply integral_congr_ae
    filter_upwards [] with p
    by_cases hp : p ∈ U
    · rw [(hSlope p hp).1, (hSlope p hp).2]
    · simp [hZero p hp]
  · rw [hTan i hi φ hφ hφc hφU]
    apply integral_congr_ae
    filter_upwards [] with p
    by_cases hp : p ∈ U
    · have ht := hT p
      dsimp only at ht
      rw [(hSlope p hp).1, (hSlope p hp).2, hD p hp] at ht
      fin_cases i
      · simpa using congrArg (φ p * ·) ht.1.symm
      · simpa using congrArg (φ p * ·) ht.2.symm
      · exact (hi rfl).elim
    · simp [hZero p hp]


/-- Inverse Cartesian coordinates in the ambient Brownian space. -/
def rellichCartesianPoint (w : Phase × ℝ) : Harmonic.Ambient 3 :=
  WithLp.toLp 2 ![w.1.1, w.1.2, w.2]

@[simp] theorem cartCoordinates_rellichCartesianPoint (w : Phase × ℝ) :
    cartCoordinates (rellichCartesianPoint w) = w := rfl

/-- The closed physical cap of a single affine graph is a set of unique
one-sided derivatives at each bottom point over the interior of the square. -/
theorem uniqueDiffWithinAt_affineRellichGraphCap {L M a p₁ p₂ : ℝ}
    {p : Phase} (hpi : 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < L)
    (hGap : a + p₁ * p.1 + p₂ * p.2 < M) :
    let P := fun q : Phase ↦ a + p₁ * q.1 + p₂ * q.2
    UniqueDiffWithinAt ℝ (rellichGraphCap P L M) (p, P p) := by
  let P := fun q : Phase ↦ a + p₁ * q.1 + p₂ * q.2
  let C := rellichGraphCap P L M
  let O : Set (Phase × ℝ) := ((Ioo 0 L ×ˢ Ioo 0 L) ×ˢ (univ : Set ℝ)) ∩
    {w | P w.1 < w.2} ∩ {w | w.2 < M}
  have hP : Continuous P := by unfold P; fun_prop
  have hO : IsOpen O := ((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ |>.inter
    (isOpen_lt (hP.comp continuous_fst) continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)
  have hOC : O ⊆ C := by
    intro w hw
    obtain ⟨⟨⟨⟨hx, hy⟩, _⟩, hz⟩, hz'⟩ := hw
    exact ⟨⟨⟨hx.1.le, hy.1.le⟩, ⟨hx.2.le, hy.2.le⟩⟩, hz.le, hz'.le⟩
  have hC : Convex ℝ C := by
    intro x hx y hy α β hα hβ hsum
    rcases hx with ⟨⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩⟩, hxz, hxz'⟩
    rcases hy with ⟨⟨⟨hy₁, hy₂⟩, ⟨hy₁', hy₂'⟩⟩, hyz, hyz'⟩
    have hscalar {lo u v hi : ℝ} (hu : lo ≤ u) (hv : lo ≤ v)
        (hu' : u ≤ hi) (hv' : v ≤ hi) : lo ≤ α * u + β * v ∧ α * u + β * v ≤ hi := by
      constructor
      · calc
          lo = α * lo + β * lo := by rw [← add_mul, hsum, one_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu hα) (mul_le_mul_of_nonneg_left hv hβ)
      · calc
          α * u + β * v ≤ α * hi + β * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hu' hα) (mul_le_mul_of_nonneg_left hv' hβ)
          _ = hi := by rw [← add_mul, hsum, one_mul]
    obtain ⟨h₁, h₁'⟩ := hscalar hx₁ hy₁ hx₁' hy₁'
    obtain ⟨h₂, h₂'⟩ := hscalar hx₂ hy₂ hx₂' hy₂'
    refine ⟨⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩, ?_, ?_⟩
    · change P (α • x.1 + β • y.1) ≤ α * x.2 + β * y.2
      have hAffine : P (α • x.1 + β • y.1) = α * P x.1 + β * P y.1 := by
        change a + p₁ * (α * x.1.1 + β * y.1.1) + p₂ * (α * x.1.2 + β * y.1.2) =
          α * (a + p₁ * x.1.1 + p₂ * x.1.2) + β * (a + p₁ * y.1.1 + p₂ * y.1.2)
        linear_combination -a * hsum
      rw [hAffine]
      exact add_le_add (mul_le_mul_of_nonneg_left hxz hα) (mul_le_mul_of_nonneg_left hyz hβ)
    · change α * x.2 + β * y.2 ≤ M
      calc
        _ ≤ α * M + β * M :=
          add_le_add (mul_le_mul_of_nonneg_left hxz' hα) (mul_le_mul_of_nonneg_left hyz' hβ)
        _ = M := by rw [← add_mul, hsum, one_mul]
  have hInt : (interior C).Nonempty := by
    have hpO : (p, (P p + M)/2) ∈ O :=
      ⟨⟨⟨⟨⟨hpi.1, hpi.2.1⟩, ⟨hpi.2.2.1, hpi.2.2.2⟩⟩, mem_univ _⟩,
        by change P p < (P p + M)/2; linarith [show P p < M from hGap]⟩,
        by change (P p + M)/2 < M; linarith [show P p < M from hGap]⟩
    exact ⟨_, interior_maximal hOC hO hpO⟩
  apply uniqueDiffWithinAt_convex hC hInt
  exact subset_closure ⟨⟨⟨hpi.1.le, hpi.2.2.1.le⟩, ⟨hpi.2.1.le, hpi.2.2.2.le⟩⟩,
    le_rfl, hGap.le⟩

/-- The classical gradient of a smooth extension is the actual one-sided
Cartesian derivative of the Brownian correction on a physical cap. The
multiplier absorbs either choice of sign for the correction. -/
theorem classicalGraphTrace_eq_brownianCorrectionWithin {L M : ℝ} {P : Phase → ℝ}
    {D : Set (Harmonic.Ambient 3)} {G κ W : Phase × ℝ → ℝ} {p : Phase}
    (hG : Differentiable ℝ G) (hκ : Differentiable ℝ κ) (hW : Differentiable ℝ W)
    (hWphys : EqOn W (fun w ↦ Harmonic.planarFluxPotential (n := 2) D (rellichCartesianPoint w))
      (rellichGraphCap P L M))
    (hp : (p, P p) ∈ rellichGraphCap P L M)
    (hUnique : UniqueDiffWithinAt ℝ (rellichGraphCap P L M) (p, P p)) :
    classicalGraphTrace P (fun w ↦ G w + κ w * W w) p =
      fun i ↦ fderivWithin ℝ
        (fun w ↦ G w + κ w * Harmonic.planarFluxPotential (n := 2) D (rellichCartesianPoint w))
        (rellichGraphCap P L M) (p, P p) (cartAxis i) := by
  have heq : EqOn (fun w ↦ G w + κ w * W w)
      (fun w ↦ G w + κ w * Harmonic.planarFluxPotential (n := 2) D (rellichCartesianPoint w))
      (rellichGraphCap P L M) := by
    intro w hw
    exact congrArg (fun t ↦ G w + κ w * t) (hWphys hw)
  have hd : Differentiable ℝ (fun w ↦ G w + κ w * W w) := hG.add (hκ.mul hW)
  funext i
  change fderiv ℝ (fun w ↦ G w + κ w * W w) (p, P p) (cartAxis i) = _
  rw [← fderivWithin_congr' heq hp, fderivWithin_eq_fderiv hUnique (hd (p, P p))]


/-- Limiting conormal and tangent pairings identify the actual one-sided
Cartesian gradient of the physical Brownian correction on an affine face.
`W` is a smooth continuation of the Brownian potential from the closed cap. -/
theorem ae_eq_brownianCorrectionWithin_of_green {L M δ a p₁ p₂ : ℝ}
    {D : Set (Harmonic.Ambient 3)} {G κ W : Phase × ℝ → ℝ}
    {U : Set Phase} {g : Phase → Fin 3 → ℝ}
    (hD : IsOpen D) (hL : 0 ≤ L) (hδ : 0 < δ) (hU : IsOpen U)
    (hInside : ∀ p ∈ U, 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < L)
    (hG : ContDiff ℝ 2 G) (hκ : ContDiff ℝ 2 κ) (hW : ContDiff ℝ 2 W)
    (hTop : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      ∀ p ∈ rellichSquare L, P p + δ ≤ M)
    (hBottom : ∀ p ∈ U, rellichCartesianPoint (p, a + p₁ * p.1 + p₂ * p.2) ∉ D)
    (hWphys : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      EqOn W (fun w ↦ Harmonic.planarFluxPotential (n := 2) D (rellichCartesianPoint w))
        (rellichGraphCap P L M))
    (hg : ∀ i, LocallyIntegrableOn (fun p ↦ graphTracePairing p₁ p₂ (g p) i) U volume)
    (hTan : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      ∀ i : Fin 3, i ≠ 2 → ∀ φ : Phase → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p, φ p * graphTracePairing p₁ p₂ (g p) i) =
        ∫ p, φ p * fderiv ℝ (rellichGraphTrace P G) p (if i = 0 then (1, 0) else (0, 1)))
    (hGreen : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      ∀ φ : Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p, φ p * graphTracePairing p₁ p₂ (g p) 2) =
        ∫ w in rellichGraphCap P L M,
          rellichGreenVolume (fun w ↦ G w + κ w * W w) (rellichFaceTest P φ hδ) w) :
    let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
    ∀ᵐ p ∂(volume : Measure Phase), p ∈ U →
      g p = fun i ↦ fderivWithin ℝ
        (fun w ↦ G w + κ w * Harmonic.planarFluxPotential (n := 2) D (rellichCartesianPoint w))
        (rellichGraphCap P L M) (p, P p) (cartAxis i) := by
  let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
  let v := fun w ↦ G w + κ w * W w
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have hv : ContDiff ℝ 2 v := hG.add (hκ.mul hW)
  have hPd (p : Phase) :
      fderiv ℝ P p (1, 0) = p₁ ∧ fderiv ℝ P p (0, 1) = p₂ := by
    have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul p₁
    have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul p₂
    have h := (((hasFDerivAt_const a p).add hx).add hy).fderiv
    change fderiv ℝ P p = _ at h
    rw [h]
    simp
  have hPmem (p : Phase) (hp : p ∈ U) : p ∈ rellichSquare L := by
    obtain ⟨hx, hx', hy, hy'⟩ := hInside p hp
    exact ⟨⟨hx.le, hy.le⟩, ⟨hx'.le, hy'.le⟩⟩
  have hGap (p : Phase) (hp : p ∈ U) : P p < M := by
    have h := hTop p (hPmem p hp)
    change P p + δ ≤ M at h
    linarith
  have hCap (p : Phase) (hp : p ∈ U) : (p, P p) ∈ rellichGraphCap P L M :=
    ⟨hPmem p hp, le_rfl, (hGap p hp).le⟩
  have hData : EqOn (rellichGraphTrace P v) (rellichGraphTrace P G) U := by
    intro p hp
    have h := hWphys (hCap p hp)
    change W (p, P p) = Harmonic.planarFluxPotential (n := 2) D
      (rellichCartesianPoint (p, P p)) at h
    have hOut : rellichCartesianPoint (p, P p) ∉ D := hBottom p hp
    rw [Harmonic.planarFluxPotential_eq_zero_of_notMem hD hOut] at h
    change G (p, P p) + κ (p, P p) * W (p, P p) = G (p, P p)
    rw [h, mul_zero, add_zero]
  have hTrace := ae_eq_classicalGraphTrace_of_green (P := P) (v := v) hL hδ hP hv hTop
    hU hInside p₁ p₂ (fun p _ ↦ hPd p) hData hg hTan hGreen
  filter_upwards [hTrace] with p hp hpU
  rw [hp hpU]
  apply classicalGraphTrace_eq_brownianCorrectionWithin (hG.differentiable (by norm_num))
    (hκ.differentiable (by norm_num)) (hW.differentiable (by norm_num)) hWphys (hCap p hpU)
  exact uniqueDiffWithinAt_affineRellichGraphCap (hInside p hpU) (hGap p hpU)

#print axioms graphTracePairing_injective
#print axioms ae_eq_graphTrace_of_testPairings
#print axioms classicalGraphTrace_tangential
#print axioms classicalGraphTrace_green
#print axioms ae_eq_classicalGraphTrace_of_green
#print axioms uniqueDiffWithinAt_affineRellichGraphCap
#print axioms classicalGraphTrace_eq_brownianCorrectionWithin
#print axioms ae_eq_brownianCorrectionWithin_of_green

end

end ABG4.Periodic
