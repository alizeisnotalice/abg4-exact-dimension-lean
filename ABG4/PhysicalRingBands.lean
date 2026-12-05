module

public import ABG4.WidthAgeFlux

@[expose] public section
namespace ABG4.PhysicalRingBands
open Set Metric Filter MeasureTheory Harmonic OctadicWhitney RoundedGenerator OrientedFacetWindows
  PhysicalCoarseAge WidthAgeGeometry WidthAgeFlux
open scoped ENNReal

private noncomputable def c : ℝ := (Certificate.c : ℝ)

private noncomputable def κ : ℝ := (1/2+c)/(1/2-c)

private theorem c_pos : 0 < c := by norm_num [c,Certificate.c,Certificate.a,Certificate.w]
private theorem c_lt : c < 1/2 := by norm_num [c,Certificate.c,Certificate.a,Certificate.w]
private theorem κ_gt : 1 < κ := by
  apply (lt_div_iff₀ (sub_pos.mpr c_lt)).2
  linarith only [c_pos]

private theorem κ_times : κ*(1/2-c) = 1/2+c :=
  div_mul_cancel₀ _ (sub_pos.mpr c_lt).ne'

private theorem diagonal_eq (r : Fin 4) (x : Ambient 2) :
    ringDiagonal r x = ringQ r x - (κ*(ringP r x-c)-c) := by
  unfold ringDiagonal κ c
  ring

private theorem diagonal_height_shift (p : ℝ) :
    κ*(p-c)-c = p+(κ-1)*(p-1/2) := by
  linear_combination κ_times

private theorem ring_true_iff (r : Fin 4) (x : Ambient 2) :
    x ∈ ringCell (r,true) ↔ ringP r x ≤ 1/2 ∧ -ringP r x ≤ ringQ r x ∧ ringDiagonal r x ≤ 0 := by
  constructor
  · rintro ⟨_,hP,hLo,_,hDiag⟩
    exact ⟨hP,hLo,hDiag⟩
  · rintro ⟨hP,hLo,hDiag⟩
    have hd := hDiag
    rw [diagonal_eq] at hd
    have hp : c ≤ ringP r x := by
      by_contra! h
      have hs := mul_neg_of_pos_of_neg (zero_lt_one.trans κ_gt) (sub_neg.mpr h)
      linarith only [h,hLo,hd,hs]
    have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr κ_gt.le) (sub_nonpos.mpr hP)
    rw [diagonal_height_shift] at hd
    have hq : ringQ r x ≤ ringP r x := by linarith only [hs,hd]
    exact ⟨hp,hP,hLo,hq,hDiag⟩

private theorem ring_false_iff (r : Fin 4) (x : Ambient 2) :
    x ∈ ringCell (r,false) ↔ c ≤ ringP r x ∧ ringQ r x ≤ ringP r x ∧ 0 ≤ ringDiagonal r x := by
  constructor
  · rintro ⟨hP,_,_,hHi,hDiag⟩
    exact ⟨hP,hHi,hDiag⟩
  · rintro ⟨hP,hHi,hDiag⟩
    have hd := hDiag
    rw [diagonal_eq] at hd
    have hp : ringP r x ≤ 1/2 := by
      by_contra! h
      have hs := mul_pos (sub_pos.mpr κ_gt) (sub_pos.mpr h)
      rw [diagonal_height_shift] at hd
      linarith only [hs,hd,hHi]
    have hs := mul_nonneg (show 0 ≤ κ+1 by linarith only [κ_gt]) (sub_nonneg.mpr hP)
    have hq : -ringP r x ≤ ringQ r x := by linarith only [hs,hd]
    exact ⟨hP,hp,hq,hHi,hDiag⟩

private theorem continuous_frameP (r : Fin 4) : Continuous (ringP r) := by
  have h0 : Continuous (fun x : Ambient 2 => x.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : Ambient 2 => x.ofLp 1) := PiLp.continuous_apply 2 _ 1
  fin_cases r
  · exact h0
  · exact h1
  · exact h0.neg
  · exact h1.neg

private theorem continuous_frameQ (r : Fin 4) : Continuous (ringQ r) := by
  have h0 : Continuous (fun x : Ambient 2 => x.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : Ambient 2 => x.ofLp 1) := PiLp.continuous_apply 2 _ 1
  fin_cases r
  · exact h1
  · exact h0.neg
  · exact h1.neg
  · exact h0

private theorem continuous_ring_diag (r : Fin 4) : Continuous (ringDiagonal r) := by
  have h : ringDiagonal r = (fun x => ringQ r x - (κ*(ringP r x-c)-c)) :=
    funext (diagonal_eq r)
  rw [h]
  exact (continuous_frameQ r).sub
    ((continuous_const.mul ((continuous_frameP r).sub continuous_const)).sub continuous_const)

private theorem true_frontier_active {r : Fin 4} {x : Ambient 2}
    (hx : x ∈ frontier (ringCell (r,true))) :
    ringQ r x = -ringP r x ∨ ringP r x = 1/2 ∨ ringDiagonal r x = 0 := by
  have hMem : x ∈ ringCell (r,true) := (ringCell_closed _).closure_eq ▸ hx.1
  obtain ⟨hP,hQ,hD⟩ := (ring_true_iff r x).mp hMem
  by_contra! hn
  let S := {y | ringP r y < 1/2} ∩ {y | -ringP r y < ringQ r y} ∩
    {y | ringDiagonal r y < 0}
  have hOpen : IsOpen S :=
    ((isOpen_lt (continuous_frameP r) continuous_const).inter
      (isOpen_lt (continuous_frameP r).neg (continuous_frameQ r))).inter
      (isOpen_lt (continuous_ring_diag r) continuous_const)
  have hxS : x ∈ S := ⟨⟨lt_of_le_of_ne hP hn.2.1,lt_of_le_of_ne hQ hn.1.symm⟩,
    lt_of_le_of_ne hD hn.2.2⟩
  exact hx.2 (interior_maximal (t := S) (fun y hy => (ring_true_iff r y).mpr
    ⟨hy.1.1.le,hy.1.2.le,hy.2.le⟩) hOpen hxS)

private theorem false_frontier_active {r : Fin 4} {x : Ambient 2}
    (hx : x ∈ frontier (ringCell (r,false))) :
    ringP r x = c ∨ ringQ r x = ringP r x ∨ ringDiagonal r x = 0 := by
  have hMem : x ∈ ringCell (r,false) := (ringCell_closed _).closure_eq ▸ hx.1
  obtain ⟨hP,hQ,hD⟩ := (ring_false_iff r x).mp hMem
  by_contra! hn
  let S := {y | c < ringP r y} ∩ {y | ringQ r y < ringP r y} ∩
    {y | 0 < ringDiagonal r y}
  have hOpen : IsOpen S :=
    ((isOpen_lt continuous_const (continuous_frameP r)).inter
      (isOpen_lt (continuous_frameQ r) (continuous_frameP r))).inter
      (isOpen_lt continuous_const (continuous_ring_diag r))
  have hxS : x ∈ S := ⟨⟨lt_of_le_of_ne hP hn.1.symm,lt_of_le_of_ne hQ hn.2.1⟩,
    lt_of_le_of_ne hD hn.2.2.symm⟩
  exact hx.2 (interior_maximal (t := S) (fun y hy => (ring_false_iff r y).mpr
    ⟨hy.1.1.le,hy.1.2.le,hy.2.le⟩) hOpen hxS)

private theorem ringPoint_reconstruct (r : Fin 4) (x : Ambient 2) :
    ringPoint r (ringP r x) (ringQ r x) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases r <;> fin_cases i <;> simp [ringPoint,ringP,ringQ,xCoord,yCoord,point]

private theorem ringPoint_affine (r : Fin 4) (u a b d e : ℝ) :
    (1-u) • ringPoint r a b + u • ringPoint r d e =
      ringPoint r ((1-u)*a+u*d) ((1-u)*b+u*e) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases r <;> fin_cases i <;>
    simp [ringPoint,point,smul_eq_mul] <;>
    ring

private theorem ring_side_vertices (r : Fin 4) (b : Bool) :
    let A := ringPoint r c (-c)
    let B := if b then ringPoint r (1/2) (-1/2) else ringPoint r c c
    let C := ringPoint r (1/2) (1/2)
    (ringSideStart ((r,b),0) = A ∧ ringSideEnd ((r,b),0) = B) ∧
    (ringSideStart ((r,b),1) = B ∧ ringSideEnd ((r,b),1) = C) ∧
    (ringSideStart ((r,b),2) = C ∧ ringSideEnd ((r,b),2) = A) := by
  norm_num [ringSideStart,ringSideEnd,ringVertex,c,Fin.reduceAdd]

/-- Every actual marked flat-ring frontier point lies on one of its
three marked segments with a unit-interval parameter. -/
theorem ring_frontier_segment {i : Fin 4 × Bool} {x : Ambient 2}
    (hx : x ∈ frontier (ringCell i)) :
    ∃ e : Fin 3, ∃ u ∈ Icc (0:ℝ) 1,
      x = (1-u) • ringSideStart (i,e)+u • ringSideEnd (i,e) := by
  obtain ⟨r,b⟩ := i
  have hMem : x ∈ ringCell (r,b) := (ringCell_closed _).closure_eq ▸ hx.1
  obtain ⟨hp₀,hp₁,hq₀,hq₁,_⟩ := hMem
  let p := ringP r x
  let q := ringQ r x
  let u := (p-c)/(1/2-c)
  have h0 : c ≤ p := hp₀
  have h1 : p ≤ 1/2 := hp₁
  have hqL : -p ≤ q := hq₀
  have hqU : q ≤ p := hq₁
  have hd := sub_pos.mpr c_lt
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h0) hd.le, (div_le_one hd).mpr (by linarith only [h1])⟩
  have hU : (1/2-c)*u = p-c := by
    dsimp [u]
    rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  have hP : (1-u)*c+u*(1/2) = p := by linarith only [hU]
  have hRe : x = ringPoint r p q := (ringPoint_reconstruct r x).symm
  have vertices := ring_side_vertices r b
  have diagonal (hh : ringDiagonal r x = 0) :
      ∃ w ∈ Icc (0:ℝ) 1,
        x = (1-w) • ringSideStart ((r,b),2)+w • ringSideEnd ((r,b),2) := by
    refine ⟨1-u,⟨sub_nonneg.mpr hu.2,by have := hu.1; linarith⟩,?_⟩
    rw [vertices.2.2.1,vertices.2.2.2,ringPoint_affine,hRe]
    have hDiag : q = κ*(p-c)-c := by rw [diagonal_eq] at hh; linarith only [hh]
    have he : κ*(p-c) = (1/2+c)*u := by rw [← hU,← mul_assoc,κ_times]
    have hP' : (1-(1-u))*(1/2)+(1-u)*c = p := by linarith only [hP]
    have hQ' : (1-(1-u))*(1/2)+(1-u)*(-c) = q := by linarith only [hDiag,he]
    rw [hP',hQ']
  cases b
  · rcases false_frontier_active hx with he|he|he
    · change p = c at he
      let w := (q+c)/(2*c)
      have hPos : 0 < 2*c := by linarith only [c_pos]
      have hW : w ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (by linarith only [hqL,he]) hPos.le,
          (div_le_one hPos).mpr (by linarith only [hqU,he])⟩
      have hCalc : (2*c)*w = q+c := by dsimp [w]; rw [mul_comm,div_mul_cancel₀ _ hPos.ne']
      refine ⟨0,w,hW,?_⟩
      rw [vertices.1.1,vertices.1.2]
      change x = (1-w) • ringPoint r c (-c)+w • ringPoint r c c
      rw [ringPoint_affine,hRe,show (1-w)*c+w*c = p by rw [he]; ring,
        show (1-w)*(-c)+w*c = q by linarith only [hCalc]]
    · change q = p at he
      refine ⟨1,u,hu,?_⟩
      rw [vertices.2.1.1,vertices.2.1.2]
      change x = (1-u) • ringPoint r c c+u • ringPoint r (1/2) (1/2)
      rw [ringPoint_affine,hRe,hP,he]
    · obtain ⟨w,hw,he⟩ := diagonal he
      exact ⟨2,w,hw,he⟩
  · rcases true_frontier_active hx with he|he|he
    · change q = -p at he
      refine ⟨0,u,hu,?_⟩
      rw [vertices.1.1,vertices.1.2]
      change x = (1-u) • ringPoint r c (-c)+u • ringPoint r (1/2) (-1/2)
      rw [ringPoint_affine,hRe,hP,show (1-u)*(-c)+u*((-1:ℝ)/2) = q by linarith only [hP,he]]
    · change p = 1/2 at he
      let w := q+1/2
      have hw : w ∈ Icc (0:ℝ) 1 := ⟨by dsimp [w]; linarith only [hqL,he],
        by dsimp [w]; linarith only [hqU,he]⟩
      refine ⟨1,w,hw,?_⟩
      rw [vertices.2.1.1,vertices.2.1.2]
      change x = (1-w) • ringPoint r (1/2) (-1/2)+w • ringPoint r (1/2) (1/2)
      rw [ringPoint_affine,hRe,show (1-w)*(1/2)+w*(1/2) = p by rw [he]; ring,
        show (1-w)*((-1:ℝ)/2)+w*(1/2) = q by dsimp [w]; ring]
    · obtain ⟨w,hw,he⟩ := diagonal he
      exact ⟨2,w,hw,he⟩

private theorem point0 (a b : ℝ) : (point a b).ofLp 0 = a := rfl
private theorem point1 (a b : ℝ) : (point a b).ofLp 1 = b := rfl

private def normalNumerator (a b x : Ambient 2) : ℝ :=
  (b.ofLp 0-a.ofLp 0)*(x.ofLp 1-a.ofLp 1)-(b.ofLp 1-a.ofLp 1)*(x.ofLp 0-a.ofLp 0)

private theorem normalNumerator_ringPoint (r : Fin 4) (a b d e p q : ℝ) :
    normalNumerator (ringPoint r a b) (ringPoint r d e) (ringPoint r p q) =
      (d-a)*(q-b)-(e-b)*(p-a) := by
  fin_cases r <;> simp [ringPoint,normalNumerator,point0,point1] <;> ring

private theorem edge_normal_times_length {a b : Ambient 2} (h : a ≠ b) (x : Ambient 2) :
    (edgeCoordinates a b x).ofLp 1*dist a b = normalNumerator a b x := by
  let e := edgeDirection a b
  have hd : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hL : dist a b = ‖b-a‖ := by rw [dist_comm, dist_eq_norm]
  have hE (i : Fin 2) : e.ofLp i = ‖b-a‖⁻¹*(b.ofLp i-a.ofLp i) := by
    dsimp [e,edgeDirection]
    simp [h,smul_eq_mul]
  change (-(e.ofLp 1)*(x.ofLp 0-a.ofLp 0)+e.ofLp 0*(x.ofLp 1-a.ofLp 1))*dist a b = _
  rw [hL,hE,hE]
  unfold normalNumerator
  field_simp [hd.ne']
  ring

private theorem edgeCoordinates_dist (a b x y : Ambient 2) :
    dist (edgeCoordinates a b x) (edgeCoordinates a b y) = dist x y := by
  unfold edgeCoordinates
  rw [(sideFrame (edgeDirection a b) (norm_edgeDirection a b)).dist_map,dist_eq_norm,dist_eq_norm]
  congr 1
  abel

private theorem edgeCoordinates_segment (a b : Ambient 2) (u : ℝ) :
    edgeCoordinates a b ((1-u) • a+u • b) = point (u*dist a b) 0 := by
  have h : (1-u) • a+u • b-a = u • (b-a) := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  let e := edgeDirection a b
  let F := sideFrame e (norm_edgeDirection a b)
  change F ((1-u) • a+u • b-a) = _
  rw [h,F.map_smul]
  have hF : F (b-a) = point (dist a b) 0 := by
    by_cases he : a = b
    · subst b
      rw [sub_self, F.map_zero, dist_self]
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> rfl
    · have hd : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      have hD : dist a b = ‖b-a‖ := by rw [dist_comm,dist_eq_norm]
      have hClose : e = ‖b-a‖⁻¹ • (b-a) := by simp [e,edgeDirection,he]
      have hC (i : Fin 2) : e.ofLp i = ‖b-a‖⁻¹*(b-a).ofLp i := by
        rw [hClose]; rfl
      have hSq : (b-a).ofLp 0^2+(b-a).ofLp 1^2 = ‖b-a‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      · change e.ofLp 0*(b-a).ofLp 0+e.ofLp 1*(b-a).ofLp 1 = dist a b
        rw [hC,hC,hD]
        calc
          _ = ‖b-a‖⁻¹ * ((b-a).ofLp 0^2+(b-a).ofLp 1^2) := by ring
          _ = _ := by rw [hSq,pow_two,inv_mul_cancel_left₀ hd.ne']
      · change -(e.ofLp 1)*(b-a).ofLp 0+e.ofLp 0*(b-a).ofLp 1 = 0
        rw [hC,hC]
        ring
  rw [hF]
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · rfl
  · change u*(0:ℝ) = 0
    simp

private theorem ring_side_ne (i : RingSide) : ringSideStart i ≠ ringSideEnd i := by
  obtain ⟨⟨r,b⟩,j⟩ := i
  have vertices := ring_side_vertices r b
  intro h
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [vertices.1.1,vertices.1.2] at h
    cases b
    · have he := congrArg (ringQ r) h
      simp only [Bool.false_eq_true,ite_false,ringQ_ringPoint] at he
      linarith only [he,c_pos]
    · have he := congrArg (ringP r) h
      simp only [ite_true,ringP_ringPoint] at he
      linarith only [he,c_lt]
  · rw [vertices.2.1.1,vertices.2.1.2] at h
    cases b
    · have he := congrArg (ringP r) h
      simp only [Bool.false_eq_true,ite_false,ringP_ringPoint] at he
      linarith only [he,c_lt]
    · have he := congrArg (ringQ r) h
      simp only [ite_true,ringQ_ringPoint] at he
      linarith
  · rw [vertices.2.2.1,vertices.2.2.2] at h
    have he := congrArg (ringP r) h
    simp only [ringP_ringPoint] at he
    linarith only [he,c_lt]

/-- The marked side coordinates give the correctly signed supporting
half-plane, including the shared diagonal with opposite orientations. -/
theorem ring_side_normal_sign (i : RingSide) {x : Ambient 2} (hx : x ∈ ringCell i.1) :
    let v := (edgeCoordinates (ringSideStart i) (ringSideEnd i) x).ofLp 1
    if i.1.2 then 0 ≤ v else v ≤ 0 := by
  dsimp only
  have hPos : 0 < dist (ringSideStart i) (ringSideEnd i) := dist_pos.mpr (ring_side_ne i)
  have hNorm := edge_normal_times_length (ring_side_ne i) x
  obtain ⟨⟨r,b⟩,j⟩ := i
  have hX := ringPoint_reconstruct r x
  let p := ringP r x
  let q := ringQ r x
  have vertices := ring_side_vertices r b
  have hLine : (1/2-c)*(κ*(p-c)-c-q) =
      (c-1/2)*(q-1/2)-(-c-1/2)*(p-1/2) := by
    linear_combination (p-c)*κ_times
  cases b
  · have hh := (ring_false_iff r x).mp hx
    change c ≤ p ∧ q ≤ p ∧ 0 ≤ ringDiagonal r x at hh
    have hDiag : κ*(p-c)-c-q ≤ 0 := by
      have h := hh.2.2
      rw [diagonal_eq] at h
      linarith only [h]
    change (edgeCoordinates (ringSideStart ((r,false),j)) (ringSideEnd ((r,false),j)) x).ofLp 1 ≤ 0
    apply nonpos_of_mul_nonpos_left _ hPos
    rw [hNorm]
    nth_rw 1 [← hX]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · rw [vertices.1.1,vertices.1.2]
      change normalNumerator (ringPoint r c (-c)) (ringPoint r c c) (ringPoint r p q) ≤ 0
      rw [normalNumerator_ringPoint]
      have h := mul_nonneg (show 0 ≤ 2*c by linarith only [c_pos]) (sub_nonneg.mpr hh.1)
      nlinarith only [h]
    · rw [vertices.2.1.1,vertices.2.1.2]
      change normalNumerator (ringPoint r c c) (ringPoint r (1/2) (1/2))
        (ringPoint r p q) ≤ 0
      rw [normalNumerator_ringPoint]
      have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c_lt.le) (sub_nonpos.mpr hh.2.1)
      nlinarith only [h]
    · rw [vertices.2.2.1,vertices.2.2.2,normalNumerator_ringPoint,← hLine]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c_lt.le) hDiag
  · have hh := (ring_true_iff r x).mp hx
    change p ≤ 1/2 ∧ -p ≤ q ∧ ringDiagonal r x ≤ 0 at hh
    have hDiag : 0 ≤ κ*(p-c)-c-q := by
      have h := hh.2.2
      rw [diagonal_eq] at h
      linarith only [h]
    change 0 ≤ (edgeCoordinates (ringSideStart ((r,true),j)) (ringSideEnd ((r,true),j)) x).ofLp 1
    apply nonneg_of_mul_nonneg_left _ hPos
    rw [hNorm]
    nth_rw 1 [← hX]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · rw [vertices.1.1,vertices.1.2]
      change 0 ≤ normalNumerator (ringPoint r c (-c)) (ringPoint r (1/2) (-1/2))
        (ringPoint r p q)
      rw [normalNumerator_ringPoint]
      have h := mul_nonneg (sub_nonneg.mpr c_lt.le) (show 0 ≤ p+q by linarith only [hh.2.1])
      nlinarith only [h]
    · rw [vertices.2.1.1,vertices.2.1.2]
      change 0 ≤ normalNumerator (ringPoint r (1/2) (-1/2)) (ringPoint r (1/2) (1/2))
        (ringPoint r p q)
      rw [normalNumerator_ringPoint]
      linarith only [hh.1]
    · rw [vertices.2.2.1,vertices.2.2.2,normalNumerator_ringPoint,← hLine]
      exact mul_nonneg (sub_nonneg.mpr c_lt.le) hDiag

private theorem ringCell_proper (i : Fin 4 × Bool) : ringCell i ≠ univ := by
  intro h
  have hm : ringPoint i.1 1 0 ∈ ringCell i := h ▸ mem_univ _
  have hP := hm.2.1
  rw [ringP_ringPoint] at hP
  norm_num at hP

private theorem ringCell_nonempty (i : Fin 4 × Bool) : (ringCell i).Nonempty := by
  refine ⟨ringPoint i.1 c (-c), ?_⟩
  obtain ⟨r,b⟩ := i
  have hD : ringDiagonal r (ringPoint r c (-c)) = 0 := by
    rw [diagonal_eq,ringQ_ringPoint,ringP_ringPoint]
    ring
  cases b
  · apply (ring_false_iff r _).2
    rw [ringP_ringPoint,ringQ_ringPoint,hD]
    exact ⟨le_rfl,by linarith only [c_pos],le_rfl⟩
  · apply (ring_true_iff r _).2
    rw [ringP_ringPoint,ringQ_ringPoint,hD]
    exact ⟨c_lt.le,le_rfl,le_rfl⟩

private theorem ring_frontier_nonempty (i : Fin 4 × Bool) : (frontier (ringCell i)).Nonempty := by
  obtain ⟨x,hx⟩ := ringCell_nonempty i
  obtain ⟨y,hy,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (ringCell_proper i)
  exact ⟨y,hy⟩

private theorem point_dist_vertical (P : Ambient 2) (w : ℝ) :
    dist P (point (P.ofLp 0) w) = |P.ofLp 1-w| := by
  have hSq : dist P (point (P.ofLp 0) w)^2 = |P.ofLp 1-w|^2 := by
    rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two,point0,point1,dist_self,Real.dist_eq]
    ring
  nlinarith only [hSq,dist_nonneg (x := P) (y := point (P.ofLp 0) w),abs_nonneg (P.ofLp 1-w),
    sq_nonneg (dist P (point (P.ofLp 0) w)-|P.ofLp 1-w|)]

private theorem edgeCoordinates_surj (a b : Ambient 2) :
    Function.Surjective (edgeCoordinates a b) := by
  intro u
  let F := sideFrame (edgeDirection a b) (norm_edgeDirection a b)
  refine ⟨F.symm u+a,?_⟩
  change F (F.symm u+a-a) = u
  rw [add_sub_cancel_right,F.apply_symm_apply]

private theorem ring_normal_le_of_frontier_min {i : Fin 4 × Bool} {x y : Ambient 2}
    (hx : x ∈ ringCell i) (hy : infDist x (ringCell i)ᶜ = dist x y)
    (e : Fin 3) (w : ℝ)
    (hY : edgeCoordinates (ringSideStart (i,e)) (ringSideEnd (i,e)) y = point w 0) :
    |(edgeCoordinates (ringSideStart (i,e)) (ringSideEnd (i,e)) x).ofLp 1| = dist x y := by
  let E := edgeCoordinates (ringSideStart (i,e)) (ringSideEnd (i,e))
  let P := E x
  let v := P.ofLp 1
  have hi (x₁ x₂ : Ambient 2) : dist (E x₁) (E x₂) = dist x₁ x₂ :=
    edgeCoordinates_dist _ _ x₁ x₂
  have hY' : E y = point w 0 := hY
  have hg : |v| ≤ dist x y := by
    have h := PiLp.dist_apply_le P (E y) 1
    rw [hY',point1,Real.dist_eq,sub_zero,← hY'] at h
    exact h.trans_eq (hi x y)
  apply le_antisymm hg
  by_contra! hl
  let δ := (dist x y-|v|)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hl]
  have hlt : |v|+δ < dist x y := by dsimp [δ]; linarith only [hl]
  let w' := if i.2 then -δ else δ
  obtain ⟨x',hX'⟩ := edgeCoordinates_surj (ringSideStart (i,e)) (ringSideEnd (i,e))
    (point (P.ofLp 0) w')
  change E x' = point (P.ofLp 0) w' at hX'
  have hNeg : x' ∉ ringCell i := by
    intro hX
    have hSign := ring_side_normal_sign (i,e) hX
    change (if i.2 then 0 ≤ (E x').ofLp 1 else (E x').ofLp 1 ≤ 0) at hSign
    rw [hX',point1] at hSign
    cases hb : i.2 <;> simp [w',hb] at hSign
    · exact hδ.not_ge hSign
    · exact hδ.not_ge hSign
  have hMin := infDist_le_dist_of_mem (x := x) (show x' ∈ (ringCell i)ᶜ from hNeg)
  rw [hy,← hi x x',hX',point_dist_vertical] at hMin
  change dist x y ≤ |v-w'| at hMin
  have hSign := ring_side_normal_sign (i,e) hx
  change (if i.2 then 0 ≤ v else v ≤ 0) at hSign
  have hEq : |v-w'| = |v|+δ := by
    cases hb : i.2 <;> simp [w',hb] at hSign ⊢
    · rw [abs_of_nonpos (by linarith only [hSign,hδ] : v-δ ≤ 0),abs_of_nonpos hSign]
      ring
    · rw [abs_of_nonneg (by linarith only [hSign,hδ] : 0 ≤ v+δ),abs_of_nonneg hSign]
  exact hlt.not_ge (hEq ▸ hMin)

/-- The actual inner ring band is covered by the twenty-four marked inward
strips. A nearest frontier point supplies the foot on a marked side. -/
theorem ringInnerBand_subset_rectangles (r : ℝ) :
    ringInnerBand r ⊆ ⋃ i : RingSide, ringInnerRect i r := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨y₀,hy₀⟩ := mem_iUnion.mp hi.2
  obtain ⟨y,hy,hMin⟩ := exists_mem_frontier_infDist_compl_eq_dist hi.1 (ringCell_proper i)
  have hD : dist x y < r := by
    have hY₀ : (y₀ : Ambient 2) ∈ closure (ringCell i)ᶜ := by
      rw [closure_compl]
      exact y₀.property.2
    have hh := infDist_le_dist_of_mem (x := x) hY₀
    rw [infDist_closure,hMin] at hh
    exact hh.trans_lt hy₀
  obtain ⟨e,u,hu,hY⟩ := ring_frontier_segment hy
  let E := edgeCoordinates (ringSideStart (i,e)) (ringSideEnd (i,e))
  let L := ringSideLength (i,e)
  have hY' : E y = point (u*L) 0 := by
    rw [hY]
    exact edgeCoordinates_segment _ _ _
  have hNormal := ring_normal_le_of_frontier_min hi.1 hMin e (u*L) hY'
  change |(E x).ofLp 1| = dist x y at hNormal
  have hSq : dist x y ^ 2 =
      ((E x).ofLp 0-u*L)^2 + |(E x).ofLp 1|^2 := by
    rw [← edgeCoordinates_dist (ringSideStart (i,e)) (ringSideEnd (i,e)) x y]
    change dist (E x) (E y)^2 = _
    rw [hY',PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two,point0,point1,Real.dist_eq,Real.dist_eq,
      sq_abs,sub_zero,sq_abs]
  have hTang : (E x).ofLp 0 = u*L := by
    rw [hNormal] at hSq
    have hz : ((E x).ofLp 0-u*L)^2 = 0 := by linarith only [hSq]
    exact sub_eq_zero.mp (by simpa using hz)
  have hL : 0 ≤ L := dist_nonneg
  have ht : (E x).ofLp 0 ∈ Icc 0 L := by
    rw [hTang]
    exact ⟨mul_nonneg hu.1 hL, mul_le_of_le_one_left hL hu.2⟩
  have hv : -r ≤ (E x).ofLp 1 ∧ (E x).ofLp 1 ≤ r :=
    abs_le.mp (hNormal ▸ hD.le : |(E x).ofLp 1| ≤ r)
  have hSign := ring_side_normal_sign (i,e) hi.1
  apply mem_iUnion.mpr
  refine ⟨(i,e),?_⟩
  unfold ringInnerRect
  change (if i.2 then 0 ≤ (E x).ofLp 1 else (E x).ofLp 1 ≤ 0) at hSign
  cases hb : i.2 <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hSign ⊢
  · exact ⟨ht,⟨hv.1,hSign⟩⟩
  · exact ⟨ht,⟨hSign,hv.2⟩⟩

/-- The actual exterior tubes are covered by the twenty-four side strips
extended by the radius in both tangential directions. -/
theorem ringOuterBand_subset_rectangles (r : ℝ) :
    ringOuterBand r ⊆ ⋃ i : RingSide, ringOuterRect i r := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨y,hy,hMin⟩ := isClosed_frontier.exists_infDist_eq_dist (ring_frontier_nonempty i) x
  have hD : dist x y ≤ r := hMin ▸ hi.2
  obtain ⟨e,u,hu,hY⟩ := ring_frontier_segment hy
  let E := edgeCoordinates (ringSideStart (i,e)) (ringSideEnd (i,e))
  let L := ringSideLength (i,e)
  have hY' : E y = point (u*L) 0 := by
    rw [hY]
    exact edgeCoordinates_segment _ _ _
  have hh (f : Fin 2) : |(E x).ofLp f-(point (u*L) 0).ofLp f| ≤ r := by
    rw [← Real.dist_eq, ← hY']
    exact (PiLp.dist_apply_le (E x) (E y) f).trans
      ((edgeCoordinates_dist _ _ x y).le.trans hD)
  have ht := abs_le.mp (hh 0)
  have hv := abs_le.mp (hh 1)
  rw [point0] at ht
  rw [point1,sub_zero] at hv
  have hL : 0 ≤ L := dist_nonneg
  have hLow : 0 ≤ u*L := mul_nonneg hu.1 hL
  have hHigh : u*L ≤ L := mul_le_of_le_one_left hL hu.2
  refine mem_iUnion.mpr ⟨(i,e),?_⟩
  exact ⟨⟨by linarith only [ht.1,hLow],by linarith only [ht.2,hHigh]⟩,hv⟩

theorem volume_ring_bands {r : ℝ} (hr : 0 ≤ r) :
    volume (ringInnerBand r) ≤ ENNReal.ofReal (16*r) ∧
    volume (ringOuterBand r) ≤ ENNReal.ofReal (32*r+96*r^2) := by
  obtain ⟨hi,ho⟩ := ring_rectangle_area_budgets hr
  exact ⟨(measure_mono (ringInnerBand_subset_rectangles r)).trans hi,
    (measure_mono (ringOuterBand_subset_rectangles r)).trans ho⟩

private theorem ringOuterBand_in_paddedSquare (r : ℝ) :
    ringOuterBand r ⊆ square (1/2+r) := by
  intro x hx f
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨y,hy,hMin⟩ := isClosed_frontier.exists_infDist_eq_dist (ring_frontier_nonempty i) x
  have hD : dist x y ≤ r := hMin ▸ hi.2
  have hCell : y ∈ ringCell i := (ringCell_closed _).closure_eq ▸ hy.1
  obtain ⟨r₀,b⟩ := i
  obtain ⟨_,hp,hl,hu,_⟩ := hCell
  have hBound : |y.ofLp f| ≤ 1/2 := by
    apply abs_le.mpr
    fin_cases r₀ <;> fin_cases f <;> simp [ringP,ringQ,xCoord,yCoord] at hp hl hu ⊢ <;>
      constructor <;> linarith only [hp,hl,hu]
  have hDiff := (PiLp.dist_apply_le x y f).trans hD
  rw [Real.dist_eq] at hDiff
  calc
    |x.ofLp f| = |(x.ofLp f-y.ofLp f)+y.ofLp f| := by rw [sub_add_cancel]
    _ ≤ |x.ofLp f-y.ofLp f|+|y.ofLp f| := abs_add_le _ _
    _ ≤ 1/2+r := by linarith only [hBound,hDiff]

/-- The two actual projected ring failures pay the fourfold-averaged inner
density and the padded-square exterior density with their literal areas. -/
theorem groupDensity_ring_bands_charge (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in ringInnerBand r, groupDensity ν x) ≤ (19/10)*(16*r) ∧
    (∫ x in ringOuterBand (Certificate.eta : ℝ), groupDensity ν x) ≤
      6*(32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2) := by
  have hη : 0 ≤ (Certificate.eta : ℝ) := by
    norm_num [Certificate.eta]
  have hVolI := (volume_ring_bands hr).1
  have hVolO := (volume_ring_bands hη).2
  have hVolOFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVolO
  have hMeasI : volume.real (ringInnerBand r) ≤ 16*r := by
    rw [measureReal_def,← ENNReal.toReal_ofReal (show 0 ≤ 16*r by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hVolI
  have hMeasO : volume.real (ringOuterBand (Certificate.eta : ℝ)) ≤
      32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2 := by
    rw [measureReal_def,← ENNReal.toReal_ofReal
      (show 0 ≤ 32*(Certificate.eta : ℝ)+96*(Certificate.eta : ℝ)^2 by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hVolO
  constructor
  · exact (integral_inner_ring_mass ν hv r).trans
      (mul_le_mul_of_nonneg_left hMeasI (by norm_num))
  · refine (groupDensity_outer_mass ν hv (measurableSet_ringOuterBand _) hVolOFin ?_).trans
      (mul_le_mul_of_nonneg_left hMeasO (by norm_num))
    intro x hx
    exact square_norm_sq (by linarith only [hη]) (ringOuterBand_in_paddedSquare _ hx)

end ABG4.PhysicalRingBands
