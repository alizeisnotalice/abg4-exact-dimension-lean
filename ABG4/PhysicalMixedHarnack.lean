module

public import ABG4.PhysicalLongShellGeometry
public import ABG4.PhysicalCarleson
public import Harmonic.HarnackProfile

@[expose] public section
namespace ABG4.PhysicalMixedHarnack
open Set Metric MeasureTheory Harmonic PhysicalStage SixFaces PhysicalMixedLayout
  MixedPhaseGeometry PhysicalCarleson
open scoped ENNReal Laplacian

noncomputable section

private def stack (p : Ambient 2) (v : ℝ) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc p.ofLp v)

private theorem stack_coord (p : Ambient 2) (v : ℝ) (j : Fin 2) :
    (stack p v).ofLp j.castSucc = p.ofLp j := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) p.ofLp v j.castSucc = _
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem stack_base (p : Ambient 2) (v : ℝ) : dropLast (stack p v) = p := by
  apply WithLp.ofLp_injective
  funext i
  exact stack_coord p v i

@[simp] private theorem stack_height (p : Ambient 2) (v : ℝ) : (stack p v).ofLp 2 = v := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) p.ofLp v (Fin.last 2) = _
  exact Fin.snoc_last _ _

private theorem stack_reconstruct (x : Ambient 3) : stack (dropLast x) (x.ofLp 2) = x := by
  apply WithLp.ofLp_injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact stack_height _ _
  · exact stack_coord _ _ _

private theorem dist_stack_sq (p q : Ambient 2) (a b : ℝ) :
    dist (stack p a) (stack q b)^2 = dist p q^2 + (a-b)^2 := by
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 p q, Fin.sum_univ_three, Fin.sum_univ_two]
  have e0 (x : Ambient 2) (v : ℝ) : (stack x v).ofLp 0 = x.ofLp 0 := stack_coord x v 0
  have e1 (x : Ambient 2) (v : ℝ) : (stack x v).ofLp 1 = x.ofLp 1 := stack_coord x v 1
  simp only [e0,e1,stack_height,Real.dist_eq,sq_abs]

private theorem dist_stack_same_base (p : Ambient 2) (a b : ℝ) :
    dist (stack p a) (stack p b) = |a-b| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_stack_sq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add,sq_abs]

private theorem dist_dropLast_height (x y : Ambient 3) :
    dist x y ^ 2 = dist (dropLast x) (dropLast y)^2+(x.ofLp 2-y.ofLp 2)^2 := by
  conv_lhs => rw [← stack_reconstruct x,← stack_reconstruct y]
  exact dist_stack_sq _ _ _ _

private theorem dropLast_is_short (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_dropLast_height]
  exact le_add_of_nonneg_right (sq_nonneg _)

private def graphBase {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x : Ambient 3) := dropLast (C.chart.chart.symm x)

private def liftGap {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x : Ambient 2) (g : ℝ) : Ambient 3 :=
  C.chart.place (stack x (C.height x+g/octadicScale C.chart.exponent))

private theorem liftGap_base {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x : Ambient 2) (g : ℝ) :
    graphBase C (liftGap C x g) = x := by
  unfold graphBase liftGap
  change dropLast (C.chart.chart.symm (C.chart.chart _)) = x
  rw [Homeomorph.symm_apply_apply,stack_base]

private theorem liftGap_gap {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x : Ambient 2) (g : ℝ) :
    C.physicalGap (liftGap C x g) = g := by
  let w := octadicScale C.chart.exponent
  unfold LocalGraphChart.physicalGap liftGap
  change w*((C.chart.chart.symm (C.chart.chart _)).ofLp 2 -
    C.height (dropLast (C.chart.chart.symm (C.chart.chart _)))) = g
  rw [Homeomorph.symm_apply_apply,stack_height,stack_base]
  field_simp [(octadicScale_pos C.chart.exponent).ne']
  ring

private theorem liftGap_reconstruct {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x : Ambient 3) :
    liftGap C (graphBase C x) (C.physicalGap x) = x := by
  let v := C.chart.chart.symm x
  let w := octadicScale C.chart.exponent
  have hw := (octadicScale_pos C.chart.exponent).ne'
  change C.chart.chart (stack (dropLast v)
    (C.height (dropLast v)+(w*(v.ofLp 2-C.height (dropLast v)))/w)) = x
  rw [mul_comm w, mul_div_cancel_right₀ _ hw, add_sub_cancel, stack_reconstruct,
    Homeomorph.apply_symm_apply]

private theorem liftGap_vertical_dist {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (p : Ambient 2) (a b : ℝ) :
    dist (liftGap C p a) (liftGap C p b) = |a-b| := by
  unfold liftGap
  rw [C.chart.dist_place, dist_stack_same_base, add_sub_add_left_eq_sub, ← sub_div,
    abs_div, abs_of_pos (octadicScale_pos _)]
  field_simp [(octadicScale_pos C.chart.exponent).ne']

private theorem graphBase_scaled_distance {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x y : Ambient 3) :
    octadicScale C.chart.exponent * dist (graphBase C x) (graphBase C y) ≤ dist x y := by
  let p := C.chart.chart.symm x
  let q := C.chart.chart.symm y
  calc
    _ ≤ octadicScale C.chart.exponent * dist p q :=
      mul_le_mul_of_nonneg_left (dropLast_is_short p q) (octadicScale_pos _).le
    _ = dist (C.chart.chart p) (C.chart.chart q) := (C.chart.dist_place _ _).symm
    _ = _ := by simp [p,q]

private theorem liftGap_horizontal_dist {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (p q : Ambient 2) (g : ℝ) :
    dist (liftGap C p g) (liftGap C q g) ≤ (4/3:ℝ)*octadicScale C.chart.exponent*dist p q := by
  let w := octadicScale C.chart.exponent
  let a := C.height p+g/w
  let b := C.height q+g/w
  change dist (C.chart.place (stack p a)) (C.chart.place (stack q b)) ≤ _
  rw [C.chart.dist_place,mul_comm (4/3:ℝ) w,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (octadicScale_pos _).le
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_stack_sq]
  have hSlope := C.slope p q
  have hd := (pow_le_pow_left₀ (abs_nonneg _) hSlope 2)
  rw [sq_abs,mul_pow] at hd
  have hab : a-b = C.height p-C.height q := by dsimp [a,b];ring
  rw [hab,mul_pow]
  norm_num [Certificate.slope] at hd
  nlinarith only [hd,sq_nonneg (dist p q)]

private theorem gap_change_sharp {U : Set (Ambient 3)} {z : Ambient 3} {s : ℝ}
    (C : LocalGraphChart U z s) (x y : Ambient 3) :
    |C.physicalGap x-C.physicalGap y| ≤ (4/3:ℝ)*dist x y := by
  let w := octadicScale C.chart.exponent
  let p := C.chart.chart.symm x
  let q := C.chart.chart.symm y
  let h := dist (dropLast p) (dropLast q)
  let v := |p.ofLp 2-q.ofLp 2|
  have hw := octadicScale_pos C.chart.exponent
  have hd : dist x y = w*dist p q := by
    nth_rw 1 [← C.chart.chart.apply_symm_apply x, ← C.chart.chart.apply_symm_apply y]
    exact C.chart.dist_place _ _
  have hbase := C.slope (dropLast p) (dropLast q)
  rw [show (Certificate.slope:ℝ) = 13/16 by norm_num [Certificate.slope]] at hbase
  have hv : 0 ≤ v := abs_nonneg _
  have hh : 0 ≤ h := dist_nonneg
  have hBound : v+(13/16:ℝ)*h ≤ (4/3:ℝ)*dist p q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,dist_dropLast_height]
    change (v+13/16*h)^2 ≤ (4/3:ℝ)^2*(h^2+(p.ofLp 2-q.ofLp 2)^2)
    have he : (p.ofLp 2-q.ofLp 2)^2 = v^2 := (sq_abs _).symm
    rw [he]
    nlinarith only [sq_nonneg ((13/16:ℝ)*v-h),sq_nonneg h,sq_nonneg v]
  have hDiff : |(p.ofLp 2-C.height (dropLast p))-(q.ofLp 2-C.height (dropLast q))| ≤
      (4/3:ℝ)*dist p q := by
    rw [show p.ofLp 2-C.height (dropLast p)-(q.ofLp 2-C.height (dropLast q)) =
      (p.ofLp 2-q.ofLp 2)+(-(C.height (dropLast p)-C.height (dropLast q))) by ring]
    exact (abs_add_le _ _).trans
      ((by rw [abs_neg]; exact add_le_add_right hbase _ : _ ≤ v+13/16*h).trans hBound)
  change |w*(p.ofLp 2-C.height (dropLast p))-w*(q.ofLp 2-C.height (dropLast q))| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos hw,hd]
  exact (mul_le_mul_of_nonneg_left hDiff hw.le).trans_eq (by ring)

/-- Clearance from the actual complement implies a positive coarse
height gap even if the nearest model graph point is not the true boundary. -/
private theorem gap_range_of_clearance {D : Set (Ambient 3)} {z p : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hz : z ∈ frontier D) (hr : 0 < r)
    (hp : p ∈ D ∩ closedBall z (4*r)) (hClear : r/8 ≤ infDist p Dᶜ) :
    r/9 ≤ M.graph.physicalGap p ∧ M.graph.physicalGap p ≤ 16*r := by
  let C := M.graph
  let g := C.physicalGap p
  let q := liftGap C (graphBase C p) 0
  have hErr : M.error ≤ r/512 := M.error_small.le.trans (by
    have h := mul_le_mul_of_nonneg_right (by norm_num [smallError] : smallError ≤ 1/512) hr.le
    exact h.trans_eq (by ring))
  have hCe := M.center_gap hD hr hz
  have hZ : |C.physicalGap z| ≤ r/256 := by
    change -(1+(Certificate.slope:ℝ))*M.error ≤ C.physicalGap z ∧ C.physicalGap z ≤ 0 at hCe
    rw [abs_of_nonpos hCe.2]
    norm_num [Certificate.slope] at hCe
    linarith only [hCe.1,hErr,hr]
  have hP : p ∈ ball z (90*r) :=
    mem_ball.mpr ((mem_closedBall.mp hp.2).trans_lt (by linarith))
  have hDGap := M.local_gap_small hr hP hp.1
  have hL := gap_change_sharp C p z
  have hDist := mem_closedBall.mp hp.2
  have hAbs : |g| ≤ 6*r := by
    rw [show g = (C.physicalGap p-C.physicalGap z)+C.physicalGap z by dsimp [g];ring]
    exact (abs_add_le _ _).trans (by linarith only [hL,hZ,hDist,hr])
  have hQP : dist q p = |g| := by
    calc
      _ = dist (liftGap C (graphBase C p) 0) (liftGap C (graphBase C p) g) :=
        congrArg (dist q) (liftGap_reconstruct C p).symm
      _ = _ := by rw [liftGap_vertical_dist,zero_sub,abs_neg]
  have hQB : q ∈ ball z (90*r) := by
    apply mem_ball.mpr
    exact (dist_triangle q p z).trans_lt (by linarith only [hQP,hAbs,hDist,hr])
  have hOutside : q ∉ M.coarse := by
    rw [M.graph.physicalGap_test (M.ball_inside hQB)]
    change ¬ 0 < C.physicalGap (liftGap C (graphBase C p) 0)
    rw [liftGap_gap]
    exact lt_irrefl _
  obtain ⟨y,hy,hyq⟩ := M.phases.solid_rev q hOutside
  have hClear' : r/8 ≤ |g|+M.error := by
    exact hClear.trans ((infDist_le_dist_of_mem (show y ∈ Dᶜ from hy)).trans
      ((dist_triangle p q y).trans (by rw [dist_comm p q,hQP]; linarith only [hyq])))
  have hGPos : 0 ≤ g := by
    apply le_of_not_gt
    intro hg
    rw [abs_of_neg hg] at hClear'
    change -(2:ℝ)⁻¹^78*r < g at hDGap
    have hNum : (2:ℝ)⁻¹^78 ≤ 1/512 := by norm_num
    have h := mul_le_mul_of_nonneg_right hNum hr.le
    linarith only [hClear',hDGap,h,hErr,hr]
  rw [abs_of_nonneg hGPos] at hClear'
  exact ⟨by linarith only [hClear',hErr,hr],by linarith only [hAbs,le_abs_self g,hr]⟩

private theorem ball_of_positive_gap {D : Set (Ambient 3)} {z x : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hr : 0 < r) (hx : dist x z ≤ 32*r)
    (_hPos : 0 < M.graph.physicalGap x) (hUp : M.graph.physicalGap x ≤ 16*r) :
    ball x ((3/4:ℝ)*M.graph.physicalGap x) ⊆ D := by
  intro y hy
  have hyDist := mem_ball.mp hy
  have hY : y ∈ ball z (90*r) := mem_ball.mpr
    ((dist_triangle y x z).trans_lt (by linarith only [hx,hyDist,hUp,hr]))
  apply (M.local_gap hr hY).1
  have h := (abs_le.mp (gap_change_sharp M.graph y x)).1
  linarith only [h,hyDist]

private theorem profile_harnack_step {D : Set (Ambient 3)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) {p q : Ambient 3} {a : ℝ} (ha : 0 < a)
    (hDist : dist p q ≤ a) (hBall : ball q (2*a) ⊆ D) :
    planarFluxPotential D p ≤ 8*planarFluxPotential D q := by
  let f (n : ℕ) := if n = 0 then p else q
  let chain : InteriorHarnackChain D p q 1 :=
    ⟨f,fun _ => a,by simp [f],by simp [f],fun _ _ => ha,
      fun j hj => by
        have he : j = 0 := by omega
        simpa [f,he] using hDist,
      fun j _ => by simpa [f] using hBall⟩
  have hLap (x : Ambient 3) (hx : x ∈ D) : (Δ (planarFluxPotential D)) x = 0 :=
    (harmonicOnNhd_planarFluxPotential hD hUpper hBelow x hx).2.eq_of_nhds
  have h := harmonicProfile_le_harnackChain (by decide) hD hDc hCont
    (planarFluxPotential_nonneg hD hUpper hBelow)
    ((contDiffOn_planarFluxPotential hD hUpper hBelow).of_le (by simp)) hLap chain
  norm_num at h
  exact h

/-- The vertical lift from a cleared test point has sixteen steps of
relative size at most three eighths of the lower endpoint's gap. -/
private theorem profile_vertical_chain {D : Set (Ambient 3)} {z p : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (hz : z ∈ frontier D) (hr : 0 < r)
    (hp : p ∈ D ∩ closedBall z (4*r)) (hClear : r/8 ≤ infDist p Dᶜ) :
    let C := M.graph
    let q := liftGap C (graphBase C p) (16*r)
    planarFluxPotential D p ≤ (8:ℝ)^16*planarFluxPotential D q ∧
      planarFluxPotential D q ≤ (8:ℝ)^16*planarFluxPotential D p := by
  dsimp only
  let C := M.graph
  let g := C.physicalGap p
  let u := planarFluxPotential D
  obtain ⟨hg₁,hg₂⟩ : r/9 ≤ g ∧ g ≤ 16*r := gap_range_of_clearance M hD hz hr hp hClear
  have hg : 0 < g := (by positivity : 0 < r/9).trans_le hg₁
  let height (i : ℕ) := min (16*r) ((11/8:ℝ)^i*g)
  let x (i : ℕ) := liftGap C (graphBase C p) (height i)
  have hStart : height 0 = g := by simp [height,min_eq_right hg₂]
  have hEnd : height 16 = 16*r := by
    have hNum : (16:ℝ) ≤ (11/8)^16/9 := by norm_num
    have h := mul_le_mul_of_nonneg_left hg₁ (pow_nonneg (by norm_num : (0:ℝ) ≤ 11/8) 16)
    dsimp [height]
    apply min_eq_left
    calc
      _ ≤ ((11/8:ℝ)^16/9)*r := mul_le_mul_of_nonneg_right hNum hr.le
      _ = ((11/8:ℝ)^16)*(r/9) := by ring
      _ ≤ _ := h
  have hHeight (i : ℕ) : 0 < height i ∧ g ≤ height i ∧ height i ≤ 16*r := by
    refine ⟨lt_min (by positivity) (by positivity), ?_, min_le_left _ _⟩
    exact le_min hg₂ (le_mul_of_one_le_left hg.le (one_le_pow₀ (by norm_num)))
  have hMono : Monotone height := by
    intro i j hij
    exact min_le_min_left _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hij) hg.le)
  have hNext (i : ℕ) : height (i+1) ≤ (11/8)*height i := by
    by_cases h : (11/8:ℝ)^i*g ≤ 16*r
    · dsimp [height]
      rw [min_eq_right h]
      exact (min_le_right _ _).trans_eq (by rw [pow_succ]; ring)
    · dsimp [height]
      rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hGap (i : ℕ) : C.physicalGap (x i) = height i := liftGap_gap _ _ _
  have hRadius (i : ℕ) : dist (x i) z ≤ 20*r := by
    have hD := liftGap_vertical_dist C (graphBase C p) (height i) g
    change dist (x i) (liftGap C (graphBase C p) (C.physicalGap p)) = _ at hD
    rw [liftGap_reconstruct,abs_of_nonneg (sub_nonneg.mpr (hHeight i).2.1)] at hD
    exact (dist_triangle (x i) p z).trans
      (by linarith only [hD,(hHeight i).2.2,mem_closedBall.mp hp.2,hg])
  have hBalls (i : ℕ) : ball (x i) ((3/4:ℝ)*height i) ⊆ D := by
    have hNear : dist (x i) z ≤ 32*r := (hRadius i).trans (by linarith)
    have hPos : 0 < M.graph.physicalGap (x i) := by rw [show M.graph = C from rfl,hGap]; exact (hHeight i).1
    have hMax : M.graph.physicalGap (x i) ≤ 16*r := by rw [show M.graph = C from rfl,hGap]; exact (hHeight i).2.2
    simpa only [show M.graph = C from rfl,hGap] using ball_of_positive_gap M hr hNear hPos hMax
  have hStep (i : ℕ) : u (x i) ≤ 8*u (x (i+1)) ∧ u (x (i+1)) ≤ 8*u (x i) := by
    let s := (3/8:ℝ)*height i
    have hs : 0 < s := mul_pos (by norm_num) (hHeight i).1
    have hNear : dist (x i) (x (i+1)) ≤ s := by
      have hDist := liftGap_vertical_dist C (graphBase C p) (height i) (height (i+1))
      rw [abs_of_nonpos (sub_nonpos.mpr (hMono (Nat.le_succ i)))] at hDist
      change dist (x i) (x (i+1)) = _ at hDist
      dsimp [s]
      linarith only [hDist,hNext i]
    have hLo : ball (x i) (2*s) ⊆ D := by
      convert hBalls i using 2
      dsimp [s]
      ring
    have hHi : ball (x (i+1)) (2*s) ⊆ D :=
      (ball_subset_ball (by dsimp [s]; linarith only [hMono (Nat.le_succ i)])).trans (hBalls (i+1))
    have hRev : dist (x (i+1)) (x i) ≤ s := by rwa [dist_comm]
    exact ⟨profile_harnack_step hD hDc hUpper hBelow hCont hs hNear hHi,
      profile_harnack_step hD hDc hUpper hBelow hCont hs hRev hLo⟩
  have hAll (i : ℕ) : u (x 0) ≤ (8:ℝ)^i*u (x i) ∧ u (x i) ≤ (8:ℝ)^i*u (x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine ⟨ih.1.trans ?_,(hStep i).2.trans ?_⟩
      · have h := mul_le_mul_of_nonneg_left (hStep i).1 (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) i)
        convert h using 1
        rw [pow_succ,mul_assoc]
      · have h := mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 8)
        convert h using 1
        rw [pow_succ',mul_assoc]
  have hX0 : x 0 = p := by
    change liftGap C (graphBase C p) (height 0) = p
    rw [hStart,show g = C.physicalGap p from rfl,liftGap_reconstruct]
  have hX16 : x 16 = liftGap C (graphBase C p) (16*r) := by
    change liftGap C (graphBase C p) (height 16) = _
    rw [hEnd]
  simpa only [hX0,hX16] using hAll 16

private theorem dist_affine_travel (a b : Ambient 2) (s t : ℝ) :
    dist (a+s • (b-a)) (a+t • (b-a)) = |s-t| * dist a b := by
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    ← dist_eq_norm,dist_comm b a]

/-- Four consecutive points on the lifted horizontal line suffice once
both endpoints have the common physical height gap (16r). -/
private theorem profile_horizontal_chain {D : Set (Ambient 3)} {z p q : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (hz : z ∈ frontier D) (hr : 0 < r)
    (hp : p ∈ D ∩ closedBall z (4*r)) (hClear : r/8 ≤ infDist p Dᶜ)
    (hq : q ∈ closedBall z (4*r)) :
    let C := M.graph
    planarFluxPotential D (liftGap C (graphBase C p) (16*r)) ≤
      (8:ℝ)^4*planarFluxPotential D (liftGap C (graphBase C q) (16*r)) := by
  dsimp only
  let C := M.graph
  let a := graphBase C p
  let b := graphBase C q
  let w := octadicScale C.chart.exponent
  let u := planarFluxPotential D
  let base (i : ℕ) := a+((i:ℝ)/4) • (b-a)
  let x (i : ℕ) := liftGap C (base i) (16*r)
  have hBase₀ : base 0 = a := by simp [base]
  have hBase₄ : base 4 = b := by simp [base]
  have hGap (i : ℕ) : C.physicalGap (x i) = 16*r := liftGap_gap _ _ _
  have hpq : dist p q ≤ 8*r := (dist_triangle p z q).trans (by
    rw [dist_comm z q]
    linarith only [mem_closedBall.mp hp.2,mem_closedBall.mp hq])
  have hWidth : w*dist a b ≤ 8*r := (graphBase_scaled_distance C p q).trans hpq
  have hLift : dist (liftGap C a (16*r)) p ≤ 16*r := by
    obtain ⟨hlo,hhi⟩ := gap_range_of_clearance M hD hz hr hp hClear
    have hEq := liftGap_vertical_dist C a (16*r) (C.physicalGap p)
    change dist (liftGap C a (16*r)) (liftGap C (graphBase C p) (C.physicalGap p)) = _ at hEq
    rw [liftGap_reconstruct,abs_of_nonneg (sub_nonneg.mpr hhi)] at hEq
    linarith only [hEq,hlo,hr]
  have hBall (i : ℕ) (hi : i ≤ 4) : ball (x i) (12*r) ⊆ D := by
    have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    have hDist : dist (base i) a ≤ dist a b := by
      have e : dist (base i) a = dist (base i) (base 0) := congrArg (dist (base i)) hBase₀.symm
      rw [e]
      dsimp only [base]
      rw [dist_affine_travel,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left dist_nonneg (by linarith)
    have hDist' : dist (x i) (liftGap C a (16*r)) ≤ (32/3)*r := by
      refine (liftGap_horizontal_dist C (base i) a _).trans ?_
      rw [dist_comm (base i) a] at hDist
      rw [dist_comm a (base i)] at hDist
      have h := mul_le_mul_of_nonneg_left hDist (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (octadicScale_pos C.chart.exponent).le)
      linarith only [h,hWidth,show (4/3:ℝ)*w*dist a b = (4/3)*(w*dist a b) by ring]
    have hLocation : dist (x i) z ≤ 32*r := by
      have hh := dist_triangle (x i) (liftGap C a (16*r)) z
      have hh' := dist_triangle (liftGap C a (16*r)) p z
      linarith only [hh,hh',hDist',hLift,mem_closedBall.mp hp.2,hr]
    have hGap' : M.graph.physicalGap (x i) = 16*r := hGap i
    have h := ball_of_positive_gap M hr hLocation (hGap'.symm ▸ (by positivity : 0 < 16*r)) hGap'.le
    rw [hGap', show (3/4:ℝ)*(16*r) = 12*r by ring] at h
    exact h
  have hStep (i : ℕ) (hi : i < 4) : u (x i) ≤ 8*u (x (i+1)) := by
    have hDistBase : dist (base i) (base (i+1)) = (1/4)*dist a b := by
      dsimp [base]
      rw [dist_affine_travel,Nat.cast_succ,show (i:ℝ)/4-((i:ℝ)+1)/4 = -(1/4) by ring]
      norm_num
    have hDist : dist (x i) (x (i+1)) ≤ 6*r := by
      have h := liftGap_horizontal_dist C (base i) (base (i+1)) (16*r)
      rw [hDistBase] at h
      exact h.trans (by
        have hE : (4/3:ℝ)*w*(1/4*dist a b) = (1/3)*(w*dist a b) := by ring
        rw [hE]
        linarith only [hWidth,hr])
    exact profile_harnack_step hD hDc hUpper hBelow hCont (show 0 < 6*r by positivity)
      hDist (by rw [show 2*(6*r)=12*r by ring]; exact hBall (i+1) (by omega))
  have hAll (i : ℕ) (hi : i ≤ 4) : u (x 0) ≤ (8:ℝ)^i*u (x i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := mul_le_mul_of_nonneg_left (hStep i (by omega))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) i)
      exact (ih (by omega)).trans (h.trans_eq (by rw [pow_succ,mul_assoc]))
  have h0 : x 0 = liftGap C a (16*r) := by dsimp only [x]; rw [hBase₀]
  have h4 : x 4 = liftGap C b (16*r) := by dsimp only [x]; rw [hBase₄]
  simpa only [h0,h4] using hAll 4 (by decide)

/-- The actual comparison in one bilateral graph ball. Each of two
vertical legs costs at most sixteen factors of eight and the horizontal
leg costs four. The bound is stronger than the (2^{128}) budget. -/
theorem profile_comparable_scale_of_bilateral_graph {D : Set (Ambient 3)} {z p q : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (hz : z ∈ frontier D) (hr : 0 < r)
    (hp : p ∈ D ∩ closedBall z (4*r)) (hP : r/8 ≤ infDist p Dᶜ)
    (hq : q ∈ D ∩ closedBall z (4*r)) (hQ : r/8 ≤ infDist q Dᶜ) :
    planarFluxPotential D p ≤ (2:ℝ)^108*planarFluxPotential D q := by
  let u := planarFluxPotential D
  let C := M.graph
  let a := liftGap C (graphBase C p) (16*r)
  let b := liftGap C (graphBase C q) (16*r)
  have h₁ : u p ≤ (8:ℝ)^16*u a :=
    (profile_vertical_chain M hD hDc hUpper hBelow hCont hz hr hp hP).1
  have h₂ : u a ≤ (8:ℝ)^4*u b :=
    profile_horizontal_chain M hD hDc hUpper hBelow hCont hz hr hp hP hq.2
  have h₃ : u b ≤ (8:ℝ)^16*u q :=
    (profile_vertical_chain M hD hDc hUpper hBelow hCont hz hr hq hQ).2
  calc
    _ ≤ (8:ℝ)^16*u a := h₁
    _ ≤ (8:ℝ)^16*((8:ℝ)^4*u b) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ (8:ℝ)^16*((8:ℝ)^4*((8:ℝ)^16*u q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
    _ = (2:ℝ)^108*u q := by
      rw [← mul_assoc ((8:ℝ)^4), ← mul_assoc, ← pow_add, ← pow_add,
        show (8:ℝ) = (2:ℝ)^3 by norm_num, ← pow_mul]

private theorem mixedRoot_cmpl_nonempty {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    (horizontalRoot (mixedGraft B p))ᶜ.Nonempty := by
  let x := OrientedFacetWindows.vec 0 0 (-1)
  refine ⟨x,fun hx => ?_⟩
  have h := horizontalRoot_bounded_below (mixedGraft_topology B p).1 x hx
  change -(1/10:ℝ) ≤ (-1:ℝ) at h
  norm_num at h

private theorem mixedRoot_isConnected {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    IsConnected (horizontalRoot (mixedGraft B p)) := by
  let x := OrientedFacetWindows.vec 0 0 1
  have h : x ∈ upperHalfSpace 2 := by change (0:ℝ) < 1; norm_num
  exact ⟨⟨x,Or.inl h⟩,(mixedGraft_topology B p).2.2.2.2⟩

/-- Every physical boundary ball of the actual mixed root satisfies the
same-scale comparison required by the Carleson estimate. -/
theorem actual_mixed_comparable_scale {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    ComparableScaleBound (horizontalRoot (mixedGraft B p)) := by
  let G := mixedGraft B p
  let D := horizontalRoot G
  have hTop := mixedGraft_topology B p
  have hD : IsOpen D := hTop.2.2.2.1
  have hDC : Dᶜ.Nonempty := mixedRoot_cmpl_nonempty B p
  have hCont : Continuous (planarFluxPotential D) :=
    PhysicalLongLag.continuous_rootProfile_of_exteriorCorkscrews hTop.1 hD
      (PhysicalLongLag.actual_mixed_hasExteriorCorkscrews B p)
  intro z hz r hr x hx y hy hX hY
  obtain ⟨M⟩ := actual_limiting_bilateral_graph B p hz hr
  have h := profile_comparable_scale_of_bilateral_graph M hD hDC subset_union_left
    (horizontalRoot_bounded_below hTop.1) hCont hz hr hx hX hy hY
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 108 ≤ 128))
    (planarFluxPotential_nonneg hD subset_union_left (horizontalRoot_bounded_below hTop.1) _))

/-- A fixed selection of the actual interior member of the two-sided
corkscrew at each valid center and scale. -/
noncomputable def mixedInteriorCorkscrew {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (z : Ambient 3) (r : ℝ) : Ambient 3 := by
  classical
  exact if h : z ∈ frontier (horizontalRoot (mixedGraft B p)) ∧ 0 < r then
    let M := Classical.choice (actual_limiting_bilateral_graph B p h.1 h.2)
    (M.corkscrews_with_dist (mixedGraft_topology B p).2.2.2.1 h.1 h.2).choose
    else z

theorem mixedInteriorCorkscrew_pair {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {z : Ambient 3}
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p))) {r : ℝ} (hr : 0 < r) :
    let D := horizontalRoot (mixedGraft B p)
    let x := mixedInteriorCorkscrew B p z r
    dist x z = r/4 ∧ ball x (r/8) ⊆ D ∧
      ∃ y, dist y z = r/4 ∧ ball y (r/8) ⊆ (closure D)ᶜ := by
  classical
  have h : z ∈ frontier (horizontalRoot (mixedGraft B p)) ∧ 0 < r := ⟨hz,hr⟩
  unfold mixedInteriorCorkscrew
  simp only [h]
  let M := Classical.choice (actual_limiting_bilateral_graph B p hz hr)
  have ex := M.corkscrews_with_dist (mixedGraft_topology B p).2.2.2.1 hz hr
  obtain ⟨y,hDist,hDistY,hBall,hBallY⟩ := ex.choose_spec
  exact ⟨hDist,hBall.trans inter_subset_left,y,hDistY,hBallY.trans inter_subset_left⟩

theorem mixedInteriorCorkscrew_spec {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {z : Ambient 3}
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p))) {r : ℝ} (hr : 0 < r) :
    dist (mixedInteriorCorkscrew B p z r) z = r/4 ∧
      ball (mixedInteriorCorkscrew B p z r) (r/8) ⊆ horizontalRoot (mixedGraft B p) :=
  ⟨(mixedInteriorCorkscrew_pair B p hz hr).1,(mixedInteriorCorkscrew_pair B p hz hr).2.1⟩

theorem mixedInteriorCorkscrew_admissible {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {z : Ambient 3}
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p))) {r : ℝ} (hr : 0 < r) :
    InteriorPointAtScale (horizontalRoot (mixedGraft B p)) z r (mixedInteriorCorkscrew B p z r) := by
  obtain ⟨hd,hb⟩ := mixedInteriorCorkscrew_spec B p hz hr
  exact interiorPointAtScale_of_ball (mixedRoot_cmpl_nonempty B p) hr hd.le hb

/-- The actual mixed root comparison from the long-age outer scale
(12t) to its selected interior corkscrew at the aperture scale (t/40). -/
theorem actual_mixed_long_carleson_aperture {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (a z : Ambient 3)
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {t : ℝ} (ht : 0 < t) (ha : dist a z ≤ 4*t) :
    let D := horizontalRoot (mixedGraft B p)
    ∀ x ∈ closedBall a (12*t), planarFluxPotential D x ≤
      (2:ℝ)^(3840+14*128)*planarFluxPotential D (mixedInteriorCorkscrew B p z (t/40)) := by
  dsimp only
  let D := horizontalRoot (mixedGraft B p)
  have hTop := mixedGraft_topology B p
  have hD : IsOpen D := hTop.2.2.2.1
  have hCont : Continuous (planarFluxPotential D) :=
    PhysicalLongLag.continuous_rootProfile_of_exteriorCorkscrews hTop.1 hD
      (PhysicalLongLag.actual_mixed_hasExteriorCorkscrews B p)
  have hCork : mixedInteriorCorkscrew B p z (16*t) ∈ D :=
    (mixedInteriorCorkscrew_admissible B p hz (by positivity)).1
  have hPos : 0 < planarFluxPotential D (mixedInteriorCorkscrew B p z (16*t)) :=
    planarFluxPotential_pos hD (mixedRoot_isConnected B p) subset_union_left
      (horizontalRoot_bounded_below hTop.1) hCork
  exact physical_long_carleson_aperture hD (mixedRoot_cmpl_nonempty B p) subset_union_left
    (horizontalRoot_bounded_below hTop.1) hCont
    (fun _ hx _ hR => PhysicalLongLag.actual_mixed_shellCone B p hx hR)
    (actual_mixed_comparable_scale B p) (mixedInteriorCorkscrew B p)
    (fun _ hx _ hR => mixedInteriorCorkscrew_admissible B p hx hR)
    a z hz ht ha hPos

/-- In the actual long-age site estimate, only the lower aperture
flux remains as an input once the aperture center is specified. -/
theorem actual_mixed_long_site_charge_of_corkscrew_aperture {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (Q : OctadicPlacement)
    {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    (hCenter : dist Q.center z ≤ 4*octadicScale Q.exponent)
    {j : ℕ} (hj : 4 ≤ j) {A hit : Set (Ambient 3)}
    (late : hit ⊆ (frontier (horizontalRoot (mixedGraft B p)) ∩
      closedBall Q.center (4*octadicScale Q.exponent)) ∩
        PhysicalAge.lateChildWindows (RoundedGenerator.roundedNodeHeight tapered) Q j)
    (lower : octadicScale Q.exponent/640*planarFluxPotential (horizontalRoot (mixedGraft B p))
      (mixedInteriorCorkscrew B p z (octadicScale Q.exponent/40)) ≤
        (horizontalRootMeasure (mixedGraft B p)).real A) :
    (horizontalRootMeasure (mixedGraft B p)).real hit ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*(horizontalRootMeasure (mixedGraft B p)).real A := by
  let t := octadicScale Q.exponent
  let D := horizontalRoot (mixedGraft B p)
  let val := planarFluxPotential D (mixedInteriorCorkscrew B p z (t/40))
  have ht : 0 < t := octadicScale_pos _
  have hNonneg : 0 ≤ val := planarFluxPotential_nonneg (mixedGraft_topology B p).2.2.2.1
    subset_union_left (horizontalRoot_bounded_below (mixedGraft_topology B p).1) _
  have hComp := actual_mixed_long_carleson_aperture B p Q.center z hz ht hCenter
  exact PhysicalLongLag.actual_mixed_long_site_charge B p Q hj late
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) hNonneg) hNonneg hComp le_rfl lower

end

end ABG4.PhysicalMixedHarnack
