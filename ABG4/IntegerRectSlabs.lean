module

public import ABG4.PeriodicGenerator

@[expose] public section
namespace ABG4.IntegerRectSlabs
open ABG4.Periodic Set
open scoped ContDiff Topology

abbrev Site := ℤ × ℤ

noncomputable def rect (a : ℝ) (i : Site) : Set Phase :=
  {q | q.1/a ∈ Icc (i.1 : ℝ) (i.1+1) ∧ q.2/a ∈ Icc (i.2 : ℝ) (i.2+1)}

theorem rect_closed (a : ℝ) (i : Site) : IsClosed (rect a i) :=
  (isClosed_Icc.preimage (continuous_fst.div_const a)).inter
    (isClosed_Icc.preimage (continuous_snd.div_const a))

theorem rect_cover (a : ℝ) : ⋃ i, rect a i = univ := by
  apply eq_univ_of_forall
  intro q
  refine mem_iUnion.mpr ⟨(⌊q.1/a⌋,⌊q.2/a⌋), ?_⟩
  exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

theorem rect_locallyFinite (a : ℝ) : LocallyFinite (rect a) := by
  intro q
  let N : Set Phase := {r | r.1/a ∈ Ioo (q.1/a-1) (q.1/a+1) ∧
    r.2/a ∈ Ioo (q.2/a-1) (q.2/a+1)}
  have hop : IsOpen N := (isOpen_Ioo.preimage (continuous_fst.div_const a)).inter
    (isOpen_Ioo.preimage (continuous_snd.div_const a))
  have qN : q ∈ N := ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  refine ⟨N, hop.mem_nhds qN, ((finite_Icc (⌊q.1/a⌋-2) (⌊q.1/a⌋+2)).prod
    (finite_Icc (⌊q.2/a⌋-2) (⌊q.2/a⌋+2))).subset ?_⟩
  rintro i ⟨r,hr,hN⟩
  have bounded {j : ℤ} {s t : ℝ} (hs : s ∈ Icc (j:ℝ) (j+1))
      (ht : s ∈ Ioo (t-1) (t+1)) : j ∈ Icc (⌊t⌋-2) (⌊t⌋+2) := by
    have hlo := Int.floor_le t
    have hhi := Int.lt_floor_add_one t
    constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith [hs.1,hs.2,ht.1,ht.2]
  exact ⟨bounded hr.1 hN.1,bounded hr.2 hN.2⟩

private theorem touching_coordinate {i j : ℤ} {x : ℝ}
    (hi : x ∈ Icc (i:ℝ) (i+1)) (hj : x ∈ Icc (j:ℝ) (j+1)) :
    i = j ∨ i+1 = j ∨ j+1 = i := by
  have h₁ : i ≤ j+1 := by exact_mod_cast hi.1.trans hj.2
  have h₂ : j ≤ i+1 := by exact_mod_cast hj.1.trans hi.2
  omega

abbrev Share (lo hi : Site → ℝ) (i j : Site) :=
  (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Nonempty

def FaceAdjacent (lo hi : Site → ℝ) : Prop :=
  ∀ i j : ℤ, Share lo hi (i,j) (i+1,j) ∧ Share lo hi (i,j) (i,j+1)

theorem rect_chains (a : ℝ) {lo hi : Site → ℝ} (edges : FaceAdjacent lo hi)
    (q : Phase) (i j : Site) (hi₀ : q ∈ rect a i) (hj₀ : q ∈ rect a j) :
    Relation.ReflTransGen
      (fun u v => q ∈ rect a u ∧ q ∈ rect a v ∧ Share lo hi u v) i j := by
  let k : Site := (j.1,i.2)
  have hk : q ∈ rect a k := ⟨hj₀.1,hi₀.2⟩
  have hx := touching_coordinate hi₀.1 hj₀.1
  have hy := touching_coordinate hi₀.2 hj₀.2
  have X : Relation.ReflTransGen
      (fun u v => q ∈ rect a u ∧ q ∈ rect a v ∧ Share lo hi u v) i k := by
    rcases hx with hx | hx | hx
    · have : k = i := by ext <;> simp [k,hx]
      rw [this]
    · apply Relation.ReflTransGen.single
      refine ⟨hi₀,hk,?_⟩
      simpa only [k,hx,Prod.mk.eta] using (edges i.1 i.2).1
    · apply Relation.ReflTransGen.single
      refine ⟨hi₀,hk,?_⟩
      rw [Share, inter_comm]
      simpa only [k,hx,Prod.mk.eta] using (edges j.1 i.2).1
  have Y : Relation.ReflTransGen
      (fun u v => q ∈ rect a u ∧ q ∈ rect a v ∧ Share lo hi u v) k j := by
    rcases hy with hy | hy | hy
    · have : k = j := by ext <;> simp [k,hy]
      rw [this]
    · apply Relation.ReflTransGen.single
      refine ⟨hk,hj₀,?_⟩
      simpa only [k,hy,Prod.mk.eta] using (edges j.1 i.2).2
    · apply Relation.ReflTransGen.single
      refine ⟨hk,hj₀,?_⟩
      rw [Share, inter_comm]
      simpa only [k,hy,Prod.mk.eta] using (edges j.1 j.2).2
  exact X.trans Y

/-- A directed adaptive partition can reuse a coarse slab on every fine
cell it owns. Only checks between horizontally or vertically adjacent fine
cells are needed to construct the real global graph, including corners. -/
theorem graph_of_rect_slabs {a : ℝ} {lo hi d : Site → ℝ}
    (slab : ∀ i, Slab (rect a i) (lo i) (hi i) (d i))
    (edges : FaceAdjacent lo hi) :
    ∃ T : Phase → ℝ, ContDiff ℝ 2 T ∧
      ∀ i q, q ∈ rect a i →
        T q ∈ Ioo (lo i) (hi i) ∧ G q (T q) = 0 ∧ d i ≤ vertical q (T q) :=
  smooth_graph_of_slabs (rect a) lo hi d slab (rect_cover a)
    (rect_closed a) (rect_locallyFinite a) (fun q i j => rect_chains a edges q i j)

theorem slab_restrict {S R : Set Phase} {lo hi d : ℝ}
    (hs : Slab S lo hi d) (hR : R ⊆ S) : Slab R lo hi d :=
  ⟨hs.width, hs.slope_pos, fun q hq => hs.lower q (hR hq),
    fun q hq => hs.upper q (hR hq), fun q hq => hs.slope q (hR hq)⟩

/-- The integer owner of a fine cell determines a coarse rectangle that
contains the entire closed fine rectangle. -/
theorem rect_subdivide {a : ℝ} {k : ℕ} (hk : 0 < k) {fine coarse : Site}
    (hx : (k:ℤ)*coarse.1 ≤ fine.1 ∧ fine.1 < (k:ℤ)*(coarse.1+1))
    (hy : (k:ℤ)*coarse.2 ≤ fine.2 ∧ fine.2 < (k:ℤ)*(coarse.2+1)) :
    rect a fine ⊆ rect (a*k) coarse := by
  intro q hq
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hcoord {r : ℝ} {f c : ℤ}
      (hf : (k:ℤ)*c ≤ f ∧ f < (k:ℤ)*(c+1)) (hr : r/a ∈ Icc (f:ℝ) (f+1)) :
      r/(a*k) ∈ Icc (c:ℝ) (c+1) := by
    have lo : (k:ℝ)*(c:ℝ) ≤ (f:ℝ) := by exact_mod_cast hf.1
    have hup : f+1 ≤ (k:ℤ)*(c+1) := by omega
    have hi : (f:ℝ)+1 ≤ (k:ℝ)*((c:ℝ)+1) := by exact_mod_cast hup
    rw [← div_div]
    exact ⟨(le_div_iff₀ hk').2 (by linarith [hr.1]),
      (div_le_iff₀ hk').2 (by linarith [hr.2])⟩
  exact ⟨hcoord hx hq.1,hcoord hy hq.2⟩

def siteShift (N : ℕ) (u : Site) (i j : ℤ) : Site :=
  (u.1+i*N,u.2+j*N)

noncomputable def phaseShift (q : Phase) (i j : ℤ) : Phase :=
  (q.1+(i : ℝ)*(2*Real.pi),q.2+(j : ℝ)*(2*Real.pi))

theorem phaseShift_mem_rect {a : ℝ} (ha : a ≠ 0) {N : ℕ} (hN : a*N = 2*Real.pi)
    {q : Phase} {u : Site} (hq : q ∈ rect a u) (i j : ℤ) :
    phaseShift q i j ∈ rect a (siteShift N u i j) := by
  have eq (r : ℝ) (k : ℤ) : (r+(k:ℝ)*(2*Real.pi))/a = r/a + (k:ℝ)*N := by
    rw [← hN]
    field_simp [ha]
  have H (l : ℤ) (r : ℝ) (k : ℤ) (hr : r/a ∈ Icc (l:ℝ) (l+1)) :
      (r+(k:ℝ)*(2*Real.pi))/a ∈ Icc (↑(l+k*N) : ℝ) (↑(l+k*N)+1) := by
    rw [eq]
    push_cast
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact ⟨H _ _ _ hq.1,H _ _ _ hq.2⟩

/-- Periodic slab data yield a periodic branch, with no extra rule for
corners or phase points on the boundary of the fundamental square. -/
theorem periodic_rect_graph {a : ℝ} (ha : a ≠ 0) {N : ℕ} (hN : a*N = 2*Real.pi)
    {lo hi d : Site → ℝ} (slab : ∀ u, Slab (rect a u) (lo u) (hi u) (d u))
    (edges : FaceAdjacent lo hi)
    (hlo : ∀ u i j, lo (siteShift N u i j) = lo u)
    (hhi : ∀ u i j, hi (siteShift N u i j) = hi u) :
    ∃ T : Phase → ℝ, ContDiff ℝ 2 T ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧
      ∀ u q, q ∈ rect a u →
        T q ∈ Ioo (lo u) (hi u) ∧ G q (T q) = 0 ∧ d u ≤ vertical q (T q) := by
  obtain ⟨T, hT,hg⟩ := graph_of_rect_slabs slab edges
  refine ⟨T,hT,?_,hg⟩
  intro q i j
  have hq : q ∈ ⋃ u, rect a u := by rw [rect_cover]; exact mem_univ q
  obtain ⟨u,hu⟩ := mem_iUnion.mp hq
  have hbase := hg u q hu
  have htrans := hg (siteShift N u i j) (phaseShift q i j) (phaseShift_mem_rect ha hN hu i j)
  rw [hlo,hhi] at htrans
  exact root_translate (slab u) hu i j hbase.2.1 (Ioo_subset_Icc_self hbase.1)
    htrans.2.1 (Ioo_subset_Icc_self htrans.1)

end ABG4.IntegerRectSlabs
