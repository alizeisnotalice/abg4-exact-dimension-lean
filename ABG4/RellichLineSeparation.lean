module

public import ABG4.RellichAffineSeams
public import Mathlib.Geometry.Euclidean.Projection

@[expose] public section

namespace ABG4.Rellich

open ABG4.PhysicalStage AffineSubspace EuclideanGeometry Harmonic Metric Set

private theorem infDist_affine_eq_norm_normalProjection
    (T : AffineSubspace ℝ (Ambient 2)) {a : Ambient 2} (ha : a ∈ T) (x : Ambient 2) :
    infDist x (T : Set (Ambient 2)) = ‖T.directionᗮ.starProjection (x - a)‖ := by
  let _ : Nonempty T := ⟨⟨a, ha⟩⟩
  rw [← dist_orthogonalProjection_eq_infDist T x, orthogonalProjection_apply_mem T ha,
    dist_eq_norm, Submodule.starProjection_orthogonal_val]
  change ‖x - (↑(T.direction.orthogonalProjectionOnto (x - a)) + a)‖ =
    ‖(x - a) - T.direction.starProjection (x - a)‖
  rw [Submodule.starProjection_apply]
  congr 1
  abel

/-- On a line meeting a distinct line at `v`, the distance to the second line
is the distance to `v` times the norm of the normal projection of a unit direction. -/
theorem exists_unit_infDist_intersecting_lines
    (S T : AffineSubspace ℝ (Ambient 2)) (hST : S ≠ T)
    (hS : Module.finrank ℝ S.direction = 1) (hT : Module.finrank ℝ T.direction = 1)
    {v : Ambient 2} (hvS : v ∈ S) (hvT : v ∈ T) :
    ∃ e ∈ S.direction, ‖e‖ = 1 ∧ 0 < ‖T.directionᗮ.starProjection e‖ ∧
      ∀ x ∈ S, infDist x (T : Set (Ambient 2)) = dist x v * ‖T.directionᗮ.starProjection e‖ := by
  have hSbot : S.direction ≠ ⊥ := by
    intro h
    have hzero : Module.finrank ℝ S.direction = 0 := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSbot
  let e := ‖u‖⁻¹ • u
  have heS : e ∈ S.direction := S.direction.smul_mem _ hu
  have hnorm : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hu0]
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hS heS he0
  have heT : e ∉ T.direction := by
    intro he
    have hle : S.direction ≤ T.direction := by
      rw [hspan]
      exact (Submodule.span_singleton_le_iff_mem e T.direction).mpr he
    have hdir := Submodule.eq_of_le_of_finrank_le hle (by rw [hT, hS])
    exact hST ((eq_iff_direction_eq_of_mem hvS hvT).2 hdir)
  have hproj : 0 < ‖T.directionᗮ.starProjection e‖ := by
    apply norm_pos_iff.mpr
    rw [Submodule.starProjection_orthogonal_val, sub_ne_zero, ne_comm,
      Ne, Submodule.starProjection_eq_self_iff]
    exact heT
  refine ⟨e, heS, hnorm, hproj, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan ▸ S.vsub_mem_direction hx hvS)
  have hxv : t • e = x - v := ht
  rw [infDist_affine_eq_norm_normalProjection T hvT, dist_eq_norm, ← hxv, map_smul,
    norm_smul, norm_smul, hnorm, mul_one]

/-- The distance to a distinct parallel affine line is a positive constant
along the first line. -/
theorem exists_const_infDist_parallel_lines
    (S T : AffineSubspace ℝ (Ambient 2)) (hST : S ≠ T) (hdir : S.direction = T.direction)
    (hS : (S : Set (Ambient 2)).Nonempty) (hT : (T : Set (Ambient 2)).Nonempty) :
    ∃ c > 0, ∀ x ∈ S, infDist x (T : Set (Ambient 2)) = c := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  have haT : a ∉ T := fun h => hST ((eq_iff_direction_eq_of_mem ha h).2 hdir)
  let _ : Nonempty T := ⟨⟨b, hb⟩⟩
  refine ⟨infDist a (T : Set (Ambient 2)), ?_, fun x hx => ?_⟩
  · rw [← dist_orthogonalProjection_eq_infDist T a]
    exact dist_pos.mpr (dist_orthogonalProjection_ne_zero_of_notMem haT ∘ dist_eq_zero.mpr)
  · have hxa : x - a ∈ T.direction := hdir ▸ S.vsub_mem_direction hx ha
    have hzero : T.directionᗮ.starProjection (x - a) = 0 := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hxa,
        sub_self]
    rw [infDist_affine_eq_norm_normalProjection T hb x, infDist_affine_eq_norm_normalProjection T hb a,
      show x - b = (x - a) + (a - b) by abel, map_add, hzero, zero_add]

private theorem direction_eq_of_nonintersecting_lines
    (S T : AffineSubspace ℝ (Ambient 2))
    (hS₁ : Module.finrank ℝ S.direction = 1) (hT₁ : Module.finrank ℝ T.direction = 1)
    (hS : (S : Set (Ambient 2)).Nonempty) (hT : (T : Set (Ambient 2)).Nonempty)
    (hdisj : ¬ ((S : Set (Ambient 2)) ∩ (T : Set (Ambient 2))).Nonempty) :
    S.direction = T.direction := by
  by_contra hne
  have hlt : S.direction < S.direction ⊔ T.direction := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have hle : T.direction ≤ S.direction := h ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hS₁, hT₁])).symm
  have hdim : Module.finrank ℝ (Ambient 2) = 2 := by simp
  have hlo := Submodule.finrank_lt_finrank_of_lt hlt
  have hhi := (S.direction ⊔ T.direction).finrank_le
  have htop : S.direction ⊔ T.direction = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  exact hdisj (inter_nonempty_of_nonempty_of_sup_direction_eq_top hS hT htop)

/-- The distance to the junction set capped at one. If there are no junctions,
the cap is one. -/
noncomputable def lineJunctionRadius (J : Set (Ambient 2)) (x : Ambient 2) : ℝ := by
  classical
  exact if J.Nonempty then min 1 (infDist x J) else 1

theorem lineJunctionRadius_le_one (J : Set (Ambient 2)) (x : Ambient 2) :
    lineJunctionRadius J x ≤ 1 := by
  classical
  by_cases hJ : J.Nonempty <;> simp [lineJunctionRadius, hJ]

theorem lineJunctionRadius_le_dist {J : Set (Ambient 2)} {x v : Ambient 2} (hv : v ∈ J) :
    lineJunctionRadius J x ≤ dist x v := by
  classical
  simpa only [lineJunctionRadius, ite_eq_left (show J.Nonempty from ⟨v, hv⟩)] using
    (min_le_right 1 (infDist x J)).trans (infDist_le_dist_of_mem hv)

theorem lineJunctionRadius_pos {J : Set (Ambient 2)} (hJ : IsClosed J) {x : Ambient 2}
    (hx : x ∉ J) : 0 < lineJunctionRadius J x := by
  classical
  by_cases hne : J.Nonempty
  · rw [lineJunctionRadius, ite_eq_left hne]
    exact lt_min zero_lt_one ((hJ.notMem_iff_infDist_pos hne).mp hx)
  · simp [lineJunctionRadius, hne]

/-- A finite family of lines admits one positive lower bound for the ratio of
line separation to the capped distance to a set containing their junctions.
The family may include empty affine subspaces and repeated lines. -/
theorem exists_uniform_infDist_separation_of_lines {ι : Type*} [Finite ι]
    (L : ι → AffineSubspace ℝ (Ambient 2)) (J : Set (Ambient 2))
    (hline : ∀ i, (L i : Set (Ambient 2)).Nonempty → Module.finrank ℝ (L i).direction = 1)
    (hJ : ∀ i j, L i ≠ L j → ∀ v ∈ L i, v ∈ L j → v ∈ J) :
    ∃ c > 0, ∀ i j, L i ≠ L j → ∀ x ∈ L i, (L j : Set (Ambient 2)).Nonempty →
      c * lineJunctionRadius J x ≤ infDist x (L j : Set (Ambient 2)) := by
  classical
  let I := {ij : ι × ι // L ij.1 ≠ L ij.2 ∧
    (L ij.1 : Set (Ambient 2)).Nonempty ∧ (L ij.2 : Set (Ambient 2)).Nonempty}
  have hpairs (ij : I) : ∃ c > 0, ∀ x ∈ L ij.1.1,
      c * lineJunctionRadius J x ≤ infDist x (L ij.1.2 : Set (Ambient 2)) := by
    obtain ⟨⟨i, j⟩, hij, hi, hj⟩ := ij
    have hi₁ := hline i hi
    have hj₁ := hline j hj
    by_cases hm : ((L i : Set (Ambient 2)) ∩ (L j : Set (Ambient 2))).Nonempty
    · obtain ⟨v, hvi, hvj⟩ := hm
      obtain ⟨e, _, _, hc, hf⟩ := exists_unit_infDist_intersecting_lines (L i) (L j)
        hij hi₁ hj₁ hvi hvj
      refine ⟨‖(L j).directionᗮ.starProjection e‖, hc, fun x hx => ?_⟩
      rw [hf x hx, mul_comm (dist x v)]
      exact mul_le_mul_of_nonneg_left (lineJunctionRadius_le_dist (hJ i j hij v hvi hvj)) hc.le
    · have hdir := direction_eq_of_nonintersecting_lines (L i) (L j) hi₁ hj₁ hi hj hm
      obtain ⟨c, hc, hf⟩ := exists_const_infDist_parallel_lines (L i) (L j) hij hdir hi hj
      refine ⟨c, hc, fun x hx => ?_⟩
      rw [hf x hx]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (lineJunctionRadius_le_one J x) hc.le
  choose C hC hbound using hpairs
  let S := insert (1 : ℝ) (range C)
  obtain ⟨c, hcS, hcmin⟩ := exists_min_image S id ((finite_range C).insert 1)
    ⟨1, mem_insert _ _⟩
  have hc : 0 < c := by
    rcases mem_insert_iff.mp hcS with he | ⟨ij, he⟩
    · subst c
      exact zero_lt_one
    · exact he ▸ hC ij
  refine ⟨c, hc, fun i j hij x hx hj => ?_⟩
  let ij : I := ⟨(i, j), hij, ⟨x, hx⟩, hj⟩
  have hcij : c ≤ C ij := hcmin (C ij) (mem_insert_of_mem _ (mem_range_self ij))
  have hr : 0 ≤ lineJunctionRadius J x := by
    by_cases hne : J.Nonempty <;> simp [lineJunctionRadius, hne, infDist_nonneg]
  exact (mul_le_mul_of_nonneg_right hcij hr).trans (hbound ij x hx)

/-- Away from the junctions, even the closed disk at a uniform fraction of the
capped junction distance misses every distinct line. -/
theorem exists_uniform_closedBall_avoids_distinct_lines {ι : Type*} [Finite ι]
    (L : ι → AffineSubspace ℝ (Ambient 2)) (J : Set (Ambient 2)) (hclosed : IsClosed J)
    (hline : ∀ i, (L i : Set (Ambient 2)).Nonempty → Module.finrank ℝ (L i).direction = 1)
    (hJ : ∀ i j, L i ≠ L j → ∀ v ∈ L i, v ∈ L j → v ∈ J) :
    ∃ c > 0, ∀ i x, x ∈ L i → x ∉ J → 0 < c * lineJunctionRadius J x ∧
      ∀ j, L i ≠ L j → Disjoint (closedBall x (c * lineJunctionRadius J x)) (L j : Set (Ambient 2)) := by
  obtain ⟨c, hc, hb⟩ := exists_uniform_infDist_separation_of_lines L J hline hJ
  refine ⟨c / 2, half_pos hc, fun i x hxi hxJ => ?_⟩
  have hr := lineJunctionRadius_pos hclosed hxJ
  refine ⟨mul_pos (half_pos hc) hr, fun j hij => Set.disjoint_left.mpr ?_⟩
  intro y hy hyj
  have hlow := hb i j hij x hxi ⟨y, hyj⟩
  have hdist := infDist_le_dist_of_mem (x := x) hyj
  rw [dist_comm x y] at hdist
  have hnear := mem_closedBall.mp hy
  nlinarith only [hlow, hdist, hnear, mul_pos hc hr]

/-- The uniform disk estimate for the actual coincidence seams of a cap. -/
theorem capProfile_exists_uniform_closedBall_avoids_distinct_coincidences (P : CapProfile) :
    ∃ c > 0, ∀ i j, P.affineHeight i ≠ P.affineHeight j →
      ∀ x ∈ capProfileCoincidence P i j, x ∉ capProfileAffineJunctions P →
      0 < c * lineJunctionRadius (capProfileAffineJunctions P) x ∧
      ∀ k l, P.affineHeight k ≠ P.affineHeight l →
      capProfileCoincidence P i j ≠ capProfileCoincidence P k l →
      Disjoint (closedBall x (c * lineJunctionRadius (capProfileAffineJunctions P) x))
        (capProfileCoincidence P k l : Set (Ambient 2)) := by
  let I := {ij : Fin P.cellCount × Fin P.cellCount // P.affineHeight ij.1 ≠ P.affineHeight ij.2}
  let L (ij : I) := capProfileCoincidence P ij.1.1 ij.1.2
  have hclosed := (finite_capProfileAffineJunctions P).isClosed
  have hline (ij : I) (hne : (L ij : Set (Ambient 2)).Nonempty) :
      Module.finrank ℝ (L ij).direction = 1 := by
    obtain ⟨x, hx⟩ := hne
    exact finrank_capProfileCoincidence P ij.2 hx
  have hJ (a b : I) (hne : L a ≠ L b) (x : Ambient 2) (ha : x ∈ L a) (hb : x ∈ L b) :
      x ∈ capProfileAffineJunctions P :=
    ⟨a.1.1, a.1.2, b.1.1, b.1.2, a.2, b.2, hne, ha, hb⟩
  obtain ⟨c, hc, hb⟩ := exists_uniform_closedBall_avoids_distinct_lines L
    (capProfileAffineJunctions P) hclosed hline hJ
  refine ⟨c, hc, fun i j hij x hx hxJ => ?_⟩
  obtain ⟨hpos, hdisj⟩ := hb ⟨(i, j), hij⟩ x hx hxJ
  exact ⟨hpos, fun k l hkl hne => hdisj ⟨(k, l), hkl⟩ hne⟩

end ABG4.Rellich
