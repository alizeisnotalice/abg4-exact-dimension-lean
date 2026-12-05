module

public import ABG4.RellichDihedralAngle
public import ABG4.RellichWedgeBarrier

@[expose] public section

namespace ABG4.Rellich

open ABG4.PhysicalStage InnerProductGeometry Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_wedgeLinearChart [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (a b : E)
    (ha : ⟪a, a⟫_ℝ = 1) (hb : ⟪b, b⟫_ℝ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ∃ f : WedgePoint ≃ₗᵢ[ℝ] E,
      f (WithLp.toLp 2 ((1 : ℂ), (0 : ℝ))) = a ∧
      f (WithLp.toLp 2 (Complex.I, (0 : ℝ))) = b := by
  classical
  let I := Fin 2 ⊕ Unit
  let S := range (Sum.inl : Fin 2 → I)
  let w : I → E := Sum.elim ![a, b] (fun _ => 0)
  have hba : ⟪b, a⟫_ℝ = 0 := by rwa [real_inner_comm]
  have han : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using ha)
  have hbn : ‖b‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hb)
  have hw : Orthonormal ℝ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with ⟨i, ⟨s, rfl⟩⟩
    rcases j with ⟨j, ⟨t, rfl⟩⟩
    fin_cases s <;> fin_cases t <;> simp [S, w, han, hbn, hab, hba]
  have hcard : Module.finrank ℝ E = Fintype.card I := by simp [I, hdim]
  obtain ⟨target, htarget⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  let source : OrthonormalBasis I ℝ WedgePoint :=
    Complex.orthonormalBasisOneI.prod (OrthonormalBasis.singleton Unit ℝ)
  have hsource0 : source (.inl 0) = WithLp.toLp 2 ((1 : ℂ), (0 : ℝ)) := by
    calc
      source (.inl 0) = WithLp.toLp 2 (Complex.orthonormalBasisOneI 0, (0 : ℝ)) :=
        OrthonormalBasis.prod_apply Complex.orthonormalBasisOneI (OrthonormalBasis.singleton Unit ℝ) _
      _ = _ := by simp
  have hsource1 : source (.inl 1) = WithLp.toLp 2 (Complex.I, (0 : ℝ)) := by
    calc
      source (.inl 1) = WithLp.toLp 2 (Complex.orthonormalBasisOneI 1, (0 : ℝ)) :=
        OrthonormalBasis.prod_apply Complex.orthonormalBasisOneI (OrthonormalBasis.singleton Unit ℝ) _
      _ = _ := by simp
  refine ⟨source.equiv target (.refl I), ?_, ?_⟩
  · rw [← hsource0, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    exact htarget (.inl 0) ⟨0, rfl⟩
  · rw [← hsource1, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    exact htarget (.inl 1) ⟨1, rfl⟩

private theorem cos_pos_iff_lt_half_pi_of_bounds {t : ℝ}
    (hlo : -(Real.pi / 2) < t) (hhi : t ≤ Real.pi + Real.pi / 2) :
    0 < Real.cos t ↔ t < Real.pi / 2 := by
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h' hhi)
  · exact fun h => Real.cos_pos_of_mem_Ioo ⟨hlo, h⟩

/-- Positivity of the two normal pairings in bisector-centered angular coordinates. -/
theorem centered_halfplanes_cos_iff {k φ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ Real.pi / 4)
    (hφ : |φ| ≤ Real.pi) :
    ((0 < Real.cos (φ + k) ∨ 0 < Real.cos (φ - k)) ↔ |φ| < Real.pi / 2 + k) ∧
    ((0 < Real.cos (φ + k) ∧ 0 < Real.cos (φ - k)) ↔ |φ| < Real.pi / 2 - k) := by
  have hπ := Real.pi_pos
  have hkπ : k ≤ Real.pi := by linarith
  have hsφ := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg φ) hφ
  have hsk := Real.sin_nonneg_of_nonneg_of_le_pi hk₀ hkπ
  have horder : Real.cos (|φ| + k) ≤ Real.cos (|φ| - k) := by
    rw [Real.cos_add, Real.cos_sub]
    linarith only [mul_nonneg hsφ hsk]
  have hminus : 0 < Real.cos (|φ| - k) ↔ |φ| < Real.pi / 2 + k := by
    rw [cos_pos_iff_lt_half_pi_of_bounds (by linarith [abs_nonneg φ]) (by linarith)]
    exact sub_lt_iff_lt_add
  have hplus : 0 < Real.cos (|φ| + k) ↔ |φ| < Real.pi / 2 - k := by
    rw [cos_pos_iff_lt_half_pi_of_bounds (by linarith [abs_nonneg φ]) (by linarith)]
    exact lt_sub_iff_add_lt.symm
  have hordered :
      ((0 < Real.cos (|φ| + k) ∨ 0 < Real.cos (|φ| - k)) ↔ |φ| < Real.pi / 2 + k) ∧
      ((0 < Real.cos (|φ| + k) ∧ 0 < Real.cos (|φ| - k)) ↔ |φ| < Real.pi / 2 - k) :=
    ⟨(or_iff_right_of_imp fun h => h.trans_le horder).trans hminus,
      (and_iff_left_of_imp fun h => h.trans_le horder).trans hplus⟩
  rcases le_total 0 φ with h | h
  · simpa only [abs_of_nonneg h] using hordered
  · have hswap₁ : Real.cos (-φ + k) = Real.cos (φ - k) := by
      rw [show -φ + k = -(φ - k) by ring, Real.cos_neg]
    have hswap₂ : Real.cos (-φ - k) = Real.cos (φ + k) := by
      rw [show -φ - k = -(φ + k) by ring, Real.cos_neg]
    simpa only [abs_of_nonpos h, hswap₁, hswap₂, or_comm, and_comm] using hordered

/-- The wall equation used for the wedge cylinder is precisely equality of
absolute principal angle with the opening half-angle, at positive radius. -/
theorem wedgeCosineWall_iff {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi)
    {z : ℂ} (hz : 0 < ‖z‖) :
    ‖z‖ * Real.cos α = z.re ↔ |z.arg| = α := by
  rw [← Complex.norm_mul_cos_arg, mul_right_inj' hz.ne', ← Real.cos_abs z.arg]
  exact (Real.strictAntiOn_cos.injOn.eq_iff ⟨hα₀, hα₁⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩).trans eq_comm

/-- A rigid chart centered on the bisector of two acute nonparallel normals.
The axial variable is unrestricted. The union and intersection have respective
half-angles `π/2 + θ/2` and `π/2 - θ/2`. -/
theorem exists_centered_rigid_wedge_chart [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (n m origin : E) (hn : n ≠ 0) (hm : m ≠ 0)
    (hθ₀ : 0 < angle n m) (hθ₁ : angle n m ≤ Real.pi / 2) :
    ∃ e : WedgePoint ≃ᵃⁱ[ℝ] E, e 0 = origin ∧ ∀ x : WedgePoint,
      let k := angle n m / 2
      let N := ⟪n, e x - origin⟫_ℝ
      let M := ⟪m, e x - origin⟫_ℝ
      ((0 < N ∨ 0 < M) ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < Real.pi / 2 + k) ∧
      ((0 < N ∧ 0 < M) ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < Real.pi / 2 - k) ∧
      (‖x.fst‖ * Real.cos (Real.pi / 2 + k) = x.fst.re → N ≤ 0 ∧ M ≤ 0) ∧
      (‖x.fst‖ * Real.cos (Real.pi / 2 - k) = x.fst.re → N ≤ 0 ∨ M ≤ 0) := by
  obtain ⟨u, v, hu, hv, huv, hnrep, hmrep⟩ :=
    exists_transverse_normal_frame n m hn hm hθ₀ hθ₁
  let k := angle n m / 2
  let c := Real.cos k
  let s := Real.sin k
  let a := c • u + s • v
  let b := (-s) • u + c • v
  have hk₀ : 0 ≤ k := by dsimp [k]; linarith
  have hk₁ : k ≤ Real.pi / 4 := by dsimp [k]; linarith
  have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
  have huu : ⟪u, u⟫_ℝ = 1 := by simp [hu]
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  have htrig : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq k
  have haa : ⟪a, a⟫_ℝ = 1 := by
    simp only [a, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      huu, hvv, huv, hvu]
    nlinarith only [htrig]
  have hbb : ⟪b, b⟫_ℝ = 1 := by
    simp only [b, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      huu, hvv, huv, hvu]
    nlinarith only [htrig]
  have hab : ⟪a, b⟫_ℝ = 0 := by
    simp only [a, b, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      huu, hvv, huv, hvu]
    ring
  have hrotu : c • a - s • b = u := by
    calc
      c • a - s • b = (c ^ 2 + s ^ 2) • u := by dsimp [a, b]; module
      _ = u := by rw [htrig, one_smul]
  have htwice : angle n m = k + k := by dsimp [k]; ring
  have hrotm : c • a + s • b = Real.cos (angle n m) • u + Real.sin (angle n m) • v := by
    rw [htwice, Real.cos_add, Real.sin_add]
    change c • a + s • b = (c * c - s * s) • u + (s * c + c * s) • v
    dsimp [a, b]
    module
  have hn' : n = ‖n‖ • (c • a - s • b) := hnrep.trans (congrArg (fun x => ‖n‖ • x) hrotu.symm)
  have hm' : m = ‖m‖ • (c • a + s • b) := hmrep.trans (congrArg (fun x => ‖m‖ • x) hrotm.symm)
  obtain ⟨f, hfa, hfb⟩ := exists_wedgeLinearChart hdim a b haa hbb hab
  let e := f.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ origin)
  refine ⟨e, ?_, fun x => ?_⟩
  · change f 0 + origin = origin
    rw [map_zero, zero_add]
  let z := x.fst
  have hd : e x - origin = f x := by
    change f x + origin - origin = f x
    exact add_sub_cancel_right _ _
  have hre : ⟪a, f x⟫_ℝ = z.re := by
    rw [← hfa, f.inner_map_map]
    simp [z, WithLp.prod_inner_apply, real_inner_eq_re_inner ℂ]
  have him : ⟪b, f x⟫_ℝ = z.im := by
    rw [← hfb, f.inner_map_map]
    simp [z, WithLp.prod_inner_apply, real_inner_eq_re_inner ℂ, Complex.mul_re]
  have hN : ⟪n, e x - origin⟫_ℝ = ‖n‖ * (‖z‖ * Real.cos (z.arg + k)) := by
    rw [hd]
    calc
      ⟪n, f x⟫_ℝ = ⟪‖n‖ • (c • a - s • b), f x⟫_ℝ := congrArg (fun p => ⟪p, f x⟫_ℝ) hn'
      _ = ‖n‖ * (c * z.re - s * z.im) := by
        simp only [real_inner_smul_left, inner_sub_left, hre, him]
      _ = _ := by
        rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, Real.cos_add]
        dsimp [c, s]
        ring
  have hM : ⟪m, e x - origin⟫_ℝ = ‖m‖ * (‖z‖ * Real.cos (z.arg - k)) := by
    rw [hd]
    calc
      ⟪m, f x⟫_ℝ = ⟪‖m‖ • (c • a + s • b), f x⟫_ℝ := congrArg (fun p => ⟪p, f x⟫_ℝ) hm'
      _ = ‖m‖ * (c * z.re + s * z.im) := by
        simp only [real_inner_smul_left, inner_add_left, hre, him]
      _ = _ := by
        rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, Real.cos_sub]
        dsimp [c, s]
        ring
  change ((0 < ⟪n, e x - origin⟫_ℝ ∨ 0 < ⟪m, e x - origin⟫_ℝ) ↔
      0 < ‖z‖ ∧ |z.arg| < Real.pi / 2 + k) ∧
    ((0 < ⟪n, e x - origin⟫_ℝ ∧ 0 < ⟪m, e x - origin⟫_ℝ) ↔
      0 < ‖z‖ ∧ |z.arg| < Real.pi / 2 - k) ∧ _
  by_cases hz : 0 < ‖z‖
  · have hπ := Real.pi_pos
    have hNpos : 0 < ⟪n, e x - origin⟫_ℝ ↔ 0 < Real.cos (z.arg + k) := by
      rw [hN, mul_pos_iff_of_pos_left (norm_pos_iff.mpr hn), mul_pos_iff_of_pos_left hz]
    have hMpos : 0 < ⟪m, e x - origin⟫_ℝ ↔ 0 < Real.cos (z.arg - k) := by
      rw [hM, mul_pos_iff_of_pos_left (norm_pos_iff.mpr hm), mul_pos_iff_of_pos_left hz]
    obtain ⟨hplus, hminus⟩ := centered_halfplanes_cos_iff hk₀ hk₁ (Complex.abs_arg_le_pi z)
    refine ⟨by simpa only [hNpos, hMpos, hz, true_and] using hplus,
      by simpa only [hNpos, hMpos, hz, true_and] using hminus, ?_, ?_⟩
    · intro hwall
      have heq := (wedgeCosineWall_iff (by linarith) (by linarith) hz).mp hwall
      have hnmem : ¬ (0 < Real.cos (z.arg + k) ∨ 0 < Real.cos (z.arg - k)) := by
        rw [hplus, heq]
        exact lt_irrefl _
      have hnon := not_or.mp hnmem
      exact ⟨le_of_not_gt (hNpos.not.mpr hnon.1), le_of_not_gt (hMpos.not.mpr hnon.2)⟩
    · intro hwall
      have heq := (wedgeCosineWall_iff (by linarith) (by linarith) hz).mp hwall
      have hnmem : ¬ (0 < Real.cos (z.arg + k) ∧ 0 < Real.cos (z.arg - k)) := by
        rw [hminus, heq]
        exact lt_irrefl _
      rcases not_and_or.mp hnmem with hn' | hm'
      · exact Or.inl (le_of_not_gt (hNpos.not.mpr hn'))
      · exact Or.inr (le_of_not_gt (hMpos.not.mpr hm'))
  · have hz0 : ‖z‖ = 0 := le_antisymm (le_of_not_gt hz) (norm_nonneg _)
    simp [hN, hM, hz0, z, k]

end ABG4.Rellich
