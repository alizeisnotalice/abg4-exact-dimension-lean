module

public import ABG4.RellichAffineSeams
public import ABG4.RellichSeamCutoff
public import ABG4.RellichTraceIdentification
public import ABG4.RellichWeakCapProfile
public import Harmonic.PlanarLayers

/-!
# Physical affine seam lines of a marked cap

Each projected coincidence line is lifted through every marked height. This
finite family covers all graph points above the projected coincidences and
has no graph points over their complement.
-/

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Harmonic MeasureTheory Set
open scoped Topology

private theorem horizontalLayer_add_affineSeams (z t : ℝ) (x y : Ambient 2) :
    horizontalLayer (z + t) (x + y) = horizontalLayer z x + horizontalLayer t y := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change (horizontalLayer (z + t) (x + y)).ofLp (Fin.last 2) =
      (horizontalLayer z x).ofLp (Fin.last 2) + (horizontalLayer t y).ofLp (Fin.last 2)
    simp only [horizontalLayer_height]
  · simp [horizontalLayer, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc]

private theorem horizontalLayer_smul_affineSeams (t z : ℝ) (x : Ambient 2) :
    horizontalLayer (t * z) (t • x) = t • horizontalLayer z x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change (horizontalLayer (t * z) (t • x)).ofLp (Fin.last 2) =
      t * (horizontalLayer z x).ofLp (Fin.last 2)
    simp only [horizontalLayer_height]
  · simp [horizontalLayer, WithLp.ofLp_smul, Pi.smul_apply, Fin.snoc_castSucc]

/-- The graph embedding of one affine height in the physical ambient space. -/
noncomputable def capProfileMarkGraph (A : Ambient 2 →ᵃ[ℝ] ℝ) : Ambient 2 →ᵃ[ℝ] Ambient 3 where
  toFun x := horizontalLayer (A x) x
  linear :=
    { toFun x := horizontalLayer (A.linear x) x
      map_add' x y := by rw [map_add, horizontalLayer_add_affineSeams]
      map_smul' t x := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, horizontalLayer_smul_affineSeams] }
  map_vadd' x v := by
    have h := A.map_vadd x v
    change A (v + x) = A.linear v + A x at h
    change horizontalLayer (A (v + x)) (v + x) =
      horizontalLayer (A.linear v) v + horizontalLayer (A x) x
    rw [h, horizontalLayer_add_affineSeams]

@[simp]
theorem dropLast_capProfileMarkGraph (A : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    dropLast (capProfileMarkGraph A x) = x := dropLast_horizontalLayer _ _

/-- Distinct affine heights with a nonempty coincidence set. -/
abbrev CapProfileCoincidenceIndex (P : CapProfile) :=
  {ij : Fin P.cellCount × Fin P.cellCount // P.affineHeight ij.1 ≠ P.affineHeight ij.2 ∧
    (capProfileCoincidence P ij.1 ij.2 : Set (Ambient 2)).Nonempty}

/-- A physical seam consists of a projected coincidence line and a height mark. -/
abbrev CapProfilePhysicalSeamIndex (P : CapProfile) :=
  CapProfileCoincidenceIndex P × Fin P.cellCount

noncomputable instance (P : CapProfile) : Fintype (CapProfilePhysicalSeamIndex P) :=
  Fintype.ofFinite _

/-- Lift a projected coincidence line by a marked affine height. -/
noncomputable def capProfilePhysicalSeam (P : CapProfile) (s : CapProfilePhysicalSeamIndex P) :
    AffineSeam Space :=
  let S := capProfileCoincidence P s.1.val.1 s.1.val.2
  let F := capProfileMarkGraph (P.affineHeight s.2)
  ⟨F s.1.property.2.choose, (S.map F).direction⟩

/-- The physical line is exactly the affine graph of its mark restricted to
the indexed projected coincidence line. -/
theorem capProfilePhysicalSeam_carrier (P : CapProfile) (s : CapProfilePhysicalSeamIndex P) :
    (capProfilePhysicalSeam P s).carrier =
      capProfileMarkGraph (P.affineHeight s.2) ''
        (capProfileCoincidence P s.1.val.1 s.1.val.2 : Set (Ambient 2)) := by
  let S := capProfileCoincidence P s.1.val.1 s.1.val.2
  let F := capProfileMarkGraph (P.affineHeight s.2)
  have hbase : F s.1.property.2.choose ∈ S.map F :=
    AffineSubspace.mem_map_of_mem _ s.1.property.2.choose_spec
  ext z
  change z -ᵥ F s.1.property.2.choose ∈ (S.map F).direction ↔ z ∈ S.map F
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hbase z

theorem finrank_capProfilePhysicalSeam (P : CapProfile) (s : CapProfilePhysicalSeamIndex P) :
    Module.finrank ℝ (capProfilePhysicalSeam P s).direction = 1 := by
  let F := capProfileMarkGraph (P.affineHeight s.2)
  have hF : Function.Injective F := fun x y h ↦ by
    simpa only [F, dropLast_capProfileMarkGraph] using congrArg (dropLast (n := 2)) h
  change Module.finrank ℝ ((capProfileCoincidence P s.1.val.1 s.1.val.2).map F).direction = 1
  rw [AffineSubspace.map_direction,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective F.linear (F.linear_injective_iff.mpr hF) _).symm]
  exact finrank_capProfileCoincidence P s.1.property.1 s.1.property.2.choose_spec

/-- Projecting any point of a physical seam gives a marked coincidence. -/
theorem dropLast_mem_coincidence_of_mem_physicalSeam (P : CapProfile)
    (s : CapProfilePhysicalSeamIndex P) {z : Space} (hz : z ∈ (capProfilePhysicalSeam P s).carrier) :
    dropLast z ∈ capProfileCoincidence P s.1.val.1 s.1.val.2 := by
  rw [capProfilePhysicalSeam_carrier] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  simpa only [dropLast_capProfileMarkGraph, SetLike.mem_coe] using hx

private theorem rellichCartesianPoint_eq_horizontalLayer (w : Phase × ℝ) :
    rellichCartesianPoint w = horizontalLayer w.2 (rellichHorizontalPoint w.1) := by
  rw [rellichHorizontalPoint_apply]
  ext i
  fin_cases i <;> rfl

/-- At a graph point, avoiding every physical seam is equivalent to its
horizontal point avoiding all coincidences of distinct marked heights. -/
theorem graph_point_off_capProfilePhysicalSeams_iff (P : CapProfile) (p : Phase) :
    (∀ s, rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉
      (capProfilePhysicalSeam P s).carrier) ↔
      ∀ i j, P.affineHeight i ≠ P.affineHeight j →
        rellichHorizontalPoint p ∉ capProfileCoincidence P i j := by
  rw [rellichCartesianPoint_eq_horizontalLayer]
  constructor
  · intro h i j hij hmem
    let x := rellichHorizontalPoint p
    obtain ⟨k, hk⟩ := P.exists_cell x
    let s : CapProfilePhysicalSeamIndex P := (⟨(i, j), hij, x, hmem⟩, k)
    apply h s
    rw [capProfilePhysicalSeam_carrier]
    refine ⟨x, hmem, ?_⟩
    change horizontalLayer (P.affineHeight k x) x = horizontalLayer (P.height x) x
    rw [P.height_eq hk]
  · intro h s hs
    have hp := dropLast_mem_coincidence_of_mem_physicalSeam P s hs
    rw [dropLast_horizontalLayer] at hp
    exact h _ _ s.1.property.1 hp

/-- The height agrees locally with one affine mark at each graph point
outside the physical seams. -/
theorem capProfile_locally_affine_off_physicalSeams (P : CapProfile) (p : Phase)
    (hp : ∀ s, rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉
      (capProfilePhysicalSeam P s).carrier) :
    ∃ (i : Fin P.cellCount) (r : ℝ), 0 < r ∧
      EqOn P.height (P.affineHeight i) (Metric.ball (rellichHorizontalPoint p) r) :=
  capProfile_locally_affine_of_no_coincidence P _ ((graph_point_off_capProfilePhysicalSeams_iff P p).mp hp)

private theorem ae_capProfile_off_coincidences (P : CapProfile) :
    ∀ᵐ x : Ambient 2, ∀ i j, P.affineHeight i ≠ P.affineHeight j → x ∉ capProfileCoincidence P i j := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : P.affineHeight i = P.affineHeight j
  · exact Eventually.of_forall fun _ hn ↦ False.elim (hn hij)
  · have hne : capProfileCoincidence P i j ≠ ⊤ := fun h ↦
      hij (AffineMap.ext fun x ↦ (mem_capProfileCoincidence P i j x).mp
        (h ▸ AffineSubspace.mem_top ℝ (Ambient 2) x))
    have ha : ∀ᵐ x : Ambient 2, x ∉ capProfileCoincidence P i j := by
      rw [ae_iff]
      have hset : {x : Ambient 2 | ¬ x ∉ capProfileCoincidence P i j} =
          (capProfileCoincidence P i j : Set (Ambient 2)) := by
        ext x
        simp only [mem_ofPred_eq, not_not, SetLike.mem_coe]
      rw [hset]
      exact Measure.addHaar_affineSubspace (volume : Measure (Ambient 2)) _ hne
    exact ha.mono fun _ hx _ ↦ hx

/-- In projected Cartesian coordinates, the graph avoids the physical seam
family almost everywhere with respect to any restricted Lebesgue measure. -/
theorem ae_capProfile_graph_off_physicalSeams (P : CapProfile) (U : Set Phase) :
    ∀ᵐ p ∂volume.restrict U, ∀ s,
      rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉
        (capProfilePhysicalSeam P s).carrier := by
  apply ae_restrict_le
  exact (measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving.ae
    (ae_capProfile_off_coincidences P)).mono fun p hp ↦
      (graph_point_off_capProfilePhysicalSeams_iff P p).mpr hp

end ABG4.Periodic
