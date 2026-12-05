module

public import ABG4.R42FoldedParentCatalog
public import ABG4.R42FoldedParentPointAttach
public import ABG4.R42FoldedParentSlope
public import ABG4.PeriodicFluxFields
public import ABG4.FacetSlopes
public import ABG4.PhysicalMixedLayout

@[expose] public section

namespace ABG4.R42CatalogAssembly

open Set Harmonic
open Finset (range)
open ABG4.DyadicInterval ABG4.FixedR42Cell ABG4.FixedR42Inputs ABG4.FixedR42RowCache
  ABG4.FixedR42Parent ABG4.FixedR42ParentGraph ABG4.FoldedParent ABG4.IntegerRectSlabs
  ABG4.ModalPartialJet ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.RowReplay
  ABG4.R42PointRows ABG4.R42FourthQuadrature ABG4.PhysicalMixedLayout
  ABG4.MaterializedPhase256 ABG4.FixedR42Center ABG4.FixedR42Row ABG4.FixedR42Entropy
open scoped ContDiff BigOperators

noncomputable section

def tileAt (n i j : ℕ) : Set Phase :=
  {q | q.1 ∈ tile (n*halfWidth) j ∧ q.2 ∈ tile (n*halfWidth) i}

def slopeSq (q : Phase) (t : ℝ) : ℝ :=
  ((phaseU q t-phaseV q t/2)^2+(3/4)*phaseV q t^2)/(vertical q t)^2

/-- 256, 512 and 1024 phase cells are unions of 4², 2² and 1² finest cells. -/
def factor (k : Fin 3) : ℕ := if k = 0 then 4 else if k = 1 then 2 else 1

/-- A slope leaf certifies the strict bound throughout a signed positive-slope slab. -/
structure SlopeLeaf (n i j : ℕ) where
  lo : ℤ
  hi : ℤ
  derivativeLower : ℝ
  slab : Slab (tileAt n i j) (q48 lo) (q48 hi) derivativeLower
  slope : ∀ q ∈ tileAt n i j, ∀ t ∈ Icc (q48 lo : ℝ) (q48 hi), slopeSq q t < (79/100 : ℝ)^2

/-- The selected leaf for a finest-grid source cell is looked up at its exact
quotient indices. Several finest cells can share one verified leaf. -/
structure SlopeCover (K : Catalog) where
  level : Fin 512 → Fin 1024 → Fin 3
  leaf (i : Fin 512) (j : Fin 1024) :
    SlopeLeaf (factor (level i j)) (i.val / factor (level i j)) (j.val / factor (level i j))
  overlap (i : Fin 512) (j : Fin 1024) :
    let p := (get K (i.val/8) (j.val/8)).1
    max p.cell.lo (leaf i j).lo ≤ min p.cell.hi (leaf i j).hi

theorem tile_div (n : ℕ) (hn : 0 < n) (i : ℕ) :
    tile halfWidth i ⊆ tile (n*halfWidth) (i/n) := by
  have hlo : (n : ℝ)*((i/n : ℕ) : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast Nat.mul_div_le i n
  have hhi : ((i+1 : ℕ) : ℝ) ≤ (n : ℝ)*((i/n+1 : ℕ) : ℝ) := by
    have h := Nat.div_add_mod i n
    have h' := Nat.mod_lt i hn
    have hh : i+1 ≤ n*(i/n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact_mod_cast hh
  unfold tile cut
  apply Icc_subset_Icc
  · convert mul_le_mul_of_nonneg_left hlo (by linarith [halfWidth_pos] : 0 ≤ 2*halfWidth) using 1; ring
  · convert mul_le_mul_of_nonneg_left hhi (by linarith [halfWidth_pos] : 0 ≤ 2*halfWidth) using 1; ring

theorem tileAt_div (n : ℕ) (hn : 0 < n) (i j : ℕ) :
    tileAt 1 i j ⊆ tileAt n (i/n) (j/n) := by
  intro q hq
  exact ⟨tile_div n hn j (by simpa only [Nat.cast_one,one_mul] using hq.1),
    tile_div n hn i (by simpa only [Nat.cast_one,one_mul] using hq.2)⟩

theorem adaptive_parent_index (i : ℕ) (k : Fin 3) :
    (i / factor k) / (8 / factor k) = i/8 := by
  fin_cases k <;> norm_num [factor] <;> omega

def slopeBlockLeaf (d : Proposal) {D : ℚ} (h : ABG4.SlopeBlockReplay.Result d D) :
    SlopeLeaf 1 d.i d.j := by
  have cell : d.phaseCell = tileAt 1 d.i d.j := by
    ext q
    have coord (l : ℕ) (x : ℝ) :
        x-(gridCut l+halfWidth) ∈ Icc (-halfWidth) halfWidth ↔ x ∈ tile halfWidth l := by
      simp only [tile,cut,gridCut,mem_Icc,Nat.cast_add,Nat.cast_one]
      constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
    exact and_congr (by simpa only [Nat.cast_one,one_mul,gridCenter] using coord d.j q.1)
      (by simpa only [Nat.cast_one,one_mul,gridCenter] using coord d.i q.2)
  refine ⟨d.lo,d.hi,D,cell ▸ h.slab,?_⟩
  intro q hq z hz
  exact h.slope q (cell.symm ▸ hq) z hz

theorem coordinate_mirror {i : ℕ} (hi : i < 1024) {x : ℝ}
    (hx : x ∈ tile halfWidth i) : 2*Real.pi-x ∈ tile halfWidth (1023-i) := by
  have h : 2*halfWidth*1024 = 2*Real.pi := by unfold halfWidth; ring
  have he : ((1023-i : ℕ) : ℝ) = 1023-(i : ℝ) := by
    rw [Nat.cast_sub (show i ≤ 1023 by omega)]; norm_num
  simp only [tile,cut,mem_Icc,Nat.cast_add,Nat.cast_one] at hx ⊢
  rw [he, ← h]
  constructor <;> linarith only [hx.1,hx.2]

theorem finite_tile_shift (q : Phase) :
    ∃ (i j : ℕ) (a b : ℤ), i < 1024 ∧ j < 1024 ∧ phaseShift q a b ∈ tileAt 1 i j := by
  let w := 2*halfWidth
  have hw : 0 < w := by dsimp [w]; linarith [halfWidth_pos]
  have hper : w*1024 = 2*Real.pi := by unfold w halfWidth; ring
  let x : ℤ := ⌊q.1/w⌋
  let y : ℤ := ⌊q.2/w⌋
  let a : ℤ := -(x/1024)
  let b : ℤ := -(y/1024)
  let i : ℕ := (y%1024).toNat
  let j : ℕ := (x%1024).toNat
  have hi' : (i : ℤ) = y%1024 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hj' : (j : ℤ) = x%1024 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hi : i < 1024 := by
    exact_mod_cast (show (i : ℤ) < 1024 by rw [hi']; exact Int.emod_lt_of_pos _ (by norm_num))
  have hj : j < 1024 := by
    exact_mod_cast (show (j : ℤ) < 1024 by rw [hj']; exact Int.emod_lt_of_pos _ (by norm_num))
  have hc : q ∈ rect w (x,y) :=
    ⟨⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩,⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩⟩
  have hs := phaseShift_mem_rect hw.ne' (N := 1024) hper hc a b
  have he : siteShift 1024 (x,y) a b = ((j : ℤ),(i : ℤ)) := by
    ext
    · change x + a*1024 = (j : ℤ)
      rw [hj']
      dsimp [a]
      omega
    · change y + b*1024 = (i : ℤ)
      rw [hi']
      dsimp [b]
      omega
  rw [he] at hs
  refine ⟨i,j,a,b,hi,hj,?_⟩
  have coord (r : ℝ) (l : ℕ) (hr : r/w ∈ Icc (l:ℝ) ((l:ℝ)+1)) :
      r ∈ tile halfWidth l := by
    change w*(l : ℝ) ≤ r ∧ r ≤ w*((l+1 : ℕ) : ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hw).1 hr.1,
      by rw [mul_comm]; exact (div_le_iff₀ hw).1 hr.2⟩
  exact ⟨by simpa only [Nat.cast_one,one_mul] using coord _ j (by exact_mod_cast hs.1),
    by simpa only [Nat.cast_one,one_mul] using coord _ i (by exact_mod_cast hs.2)⟩

theorem parent_mem_of_finest {i j : ℕ} {q : Phase} (hq : q ∈ tileAt 1 i j) :
    q ∈ parentTile (i/8) (j/8) := by
  have h := tileAt_div 8 (by decide) i j hq
  have hw : 8*halfWidth = 2*radius := by unfold halfWidth radius; ring
  simpa only [tileAt,parentTile,mem_ofPred_eq,Nat.cast_ofNat,hw] using h

private theorem source_slope (K : Catalog) (S : SlopeCover K)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (ht : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
      let p := foldedCandidate (fun y x => (get K y x).1) i j
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi))
    (i : Fin 512) (j : Fin 1024) {q : Phase} (hq : q ∈ tileAt 1 i j) :
    slopeSq q (T q) < (79/100 : ℝ)^2 := by
  let p := (get K (i.val/8) (j.val/8)).1
  let d := S.leaf i j
  have hi : i.val/8 < 64 := by omega
  have hj : j.val/8 < 128 := by omega
  have hcp : q ∈ parentCell p.cell := by
    have he := get_index K hi hj
    have hq' := parent_mem_of_finest hq
    simpa only [p,parentCell,parentTile,mem_ofPred_eq,he.1,he.2] using hq'
  have htp : T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) := by
    simpa only [p,foldedCandidate,foldParentRow,ite_eq_left hi] using
      ht (i.val/8) (by omega) (j.val/8) hj q (parent_mem_of_finest hq)
  have hd : q ∈ tileAt (factor (S.level i j)) (i.val/factor (S.level i j))
      (j.val/factor (S.level i j)) := by
    apply tileAt_div _ _ i j hq
    generalize S.level i j = k
    fin_cases k <;> decide
  have ho := S.overlap i j
  let m := max p.cell.lo d.lo
  have mono := q48_strictMono.monotone
  have hI : (Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) ∩
      Icc (q48 d.lo : ℝ) (q48 d.hi)).Nonempty :=
    ⟨q48 m,⟨mono (le_max_left _ _),mono (ho.trans (min_le_left _ _))⟩,
      ⟨mono (le_max_right _ _),mono (ho.trans (min_le_right _ _))⟩⟩
  obtain ⟨u,hu,hzu⟩ := d.slab.exists_root hd
  have hu' := Ioo_subset_Icc_self hu
  have hp := get_checked K hi hj
  have he := (parentSlab p hp.data hp.geometry).agree d.slab hcp hd hI htp hu' (hz q) hzu
  rw [he]
  exact d.slope q hd u hu'

theorem slope_from_cover (K : Catalog) (S : SlopeCover K)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (hper : ∀ q a b, T (phaseShift q a b) = T q)
    (hm : ∀ q, T (mirrorPhase q) = T q)
    (ht : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
      let p := foldedCandidate (fun y x => (get K y x).1) i j
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    ∀ q, slopeSq q (T q) < (79/100 : ℝ)^2 := by
  intro q
  obtain ⟨i,j,a,b,hi,hj,hq⟩ := finite_tile_shift q
  let r := phaseShift q a b
  have hs : slopeSq r (T r) < (79/100 : ℝ)^2 := by
    by_cases h : i < 512
    · exact source_slope K S hz ht ⟨i,h⟩ ⟨j,hj⟩ hq
    · have hmr : mirrorPhase r ∈ tileAt 1 (1023-i) (1023-j) := by
        exact ⟨by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hj (by simpa only [Nat.cast_one,one_mul] using hq.1),
          by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hi (by simpa only [Nat.cast_one,one_mul] using hq.2)⟩
      have h' := source_slope K S hz ht ⟨1023-i,by omega⟩ ⟨1023-j,by omega⟩ hmr
      simpa only [slopeSq,hm,slopeSq_mirrorPhase] using h'
  change slopeSq (phaseShift q a b) (T (phaseShift q a b)) < _ at hs
  rw [hper] at hs
  simpa only [slopeSq,phaseShift,phaseU_translate,phaseV_translate,vertical_translate] using hs

abbrev candidate (K : Catalog) (i j : ℕ) : Candidate := (get K i j).1

abbrev ParentVertical (K : Catalog) : Prop :=
  ∀ i < 64, ∀ j < 128, (denom precision : ℤ) ≤ 8*(parentRaw (candidate K i j) eZ).lo

abbrev FoldedHeight (K : Catalog) (T : Phase → ℝ) : Prop :=
  ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
    let p := foldedCandidate (candidate K) i j
    T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)

def FineContainment (p : Candidate) (s : Sample) : Prop :=
  p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi

instance (p : Candidate) (s : Sample) : Decidable (FineContainment p s) := by
  unfold FineContainment
  infer_instance

theorem fine_parent_index (i j : ℕ) (hi : i < 256) (hj : j < 256) :
    foldParentRow (i/2) (j/2) =
      if i < 128 then (i/2,j/2) else ((255-i)/2,(255-j)/2) := by
  by_cases h : i < 128
  · have h' : i/2 < 64 := by omega
    simp only [foldParentRow,ite_eq_left h,ite_eq_left h']
  · have h' : ¬ i/2 < 64 := by omega
    simp only [foldParentRow,ite_eq_right h,ite_eq_right h']
    exact Prod.ext (by omega) (by omega)

/-- An indexed finite guard ledger gives the bracket premise used by the
real attachment theorem. The row's certified index list prevents a guard
from being read at the wrong point. -/
theorem fine_containment_of_indexed (K : Catalog) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (default : Sample)
    (hrows : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (h : ∀ i < 256, ∀ j < 256,
      FineContainment (foldedCandidate (candidate K) (i/2) (j/2)) ((rows i).getD j default)) :
    ∀ i < 256, ∀ s ∈ rows i,
      FineContainment (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s := by
  intro i hi s hs
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hs
  have hrow := (hrows i hi).indices
  have hLen := congrArg List.length hrow
  simp only [List.length_map,List.length_range] at hLen
  have hj' : j < 256 := hLen ▸ hj
  have hM : j < ((rows i).map index).length := by simpa only [List.length_map] using hj
  have hR : j < ((List.range 256).map (fun j => (i,j))).length := by
    simpa only [List.length_map,List.length_range] using hj'
  have hIndex := congrArg (fun L : List (ℕ × ℕ) => L.getD j (0,0)) hrow
  rw [List.getD_eq_getElem _ _ hM, List.getD_eq_getElem _ _ hR] at hIndex
  simp only [List.getElem_map, List.getElem_range, he, index] at hIndex
  have hj_eq : s.input.cell.j = j := congrArg Prod.snd hIndex
  have hHere := h i hi j hj'
  rwa [List.getD_eq_getElem _ _ hj, he, ← hj_eq] at hHere

private theorem catalog_geometry (K : Catalog) (i : ℕ) (hi : i < 64) (j : ℕ) (hj : j < 128) :
    ParentData (candidate K i j) ∧ ParentGeometry (candidate K i j) :=
  let h := get_checked K hi hj
  ⟨h.data,h.geometry⟩

/-- A single dyadic comparison per parent transfers the required uniform
vertical margin to the whole real periodic branch. -/
theorem vertical_from_catalog (K : Catalog) (hV : ParentVertical K)
    {T : Phase → ℝ} (hper : ∀ q a b, T (phaseShift q a b) = T q) (ht : FoldedHeight K T) :
    ∀ q, (1/8 : ℝ) ≤ vertical q (T q) := by
  intro q
  obtain ⟨i,j,a,b,hi,hj,hq⟩ := finite_tile_shift q
  let r := phaseShift q a b
  let p := foldedCandidate (candidate K) (i/8) (j/8)
  have hi' : i/8 < 128 := by omega
  have hj' : j/8 < 128 := by omega
  have hr := parent_mem_of_finest hq
  have hS := folded_parent_slab (candidate K) (fun _ a _ b => get_index K a b)
    (catalog_geometry K) hi' hj'
  have hb := hS.slope r hr (T r) (ht _ hi' _ hj' r hr)
  have he := foldParentRow_bounds hi' hj'
  have hV' : (denom precision : ℝ) ≤ 8*((parentRaw p eZ).lo : ℝ) := by
    exact_mod_cast hV _ he.1 _ he.2
  have hd := denom_real_pos precision
  have h := ((le_div_iff₀ hd).2 (by linarith only [hV']) :
    (1/8 : ℝ) ≤ ((parentRaw p eZ).lo : ℝ)/denom precision).trans hb
  change (1/8 : ℝ) ≤ vertical (phaseShift q a b) (T (phaseShift q a b)) at h
  rw [hper] at h
  simpa only [phaseShift,vertical_translate] using h

/-- The literal R42 tapered zero satisfies the geometry record used by the
physical cap construction. The input slope is the strict periodic bound. -/
theorem generator_of_graph {T : Phase → ℝ}
    (hT : Continuous T) (hper : ABG4.PeriodicPropagation.PhasePeriodic T)
    (hpos : ∀ q, 0 < T q) (hz : ∀ q, G q (T q) = 0)
    (hV : ∀ q, (1/8 : ℝ) ≤ vertical q (T q))
    (hS : ∀ q, slopeSq q (T q) < (79/100 : ℝ)^2) :
    ∃ h : ABG4.TaperedGenerator.PeriodicGraphData T,
      GeneratorBounds (ABG4.TaperedGenerator.taperRoot h) := by
  have hRange (q : Phase) : T q ∈ Icc (0:ℝ) 2 := by
    refine ⟨(hpos q).le,le_of_lt ?_⟩
    by_contra! hge
    exact (ABG4.TaperedGenerator.periodicG_pos_of_two_le q hge).ne' (hz q)
  have hRatio (q : Phase) :
      (phaseU q (T q)-phaseV q (T q)/2)^2+(3/4:ℝ)*phaseV q (T q)^2 ≤
        ((79/100:ℝ)*vertical q (T q))^2 := by
    have hv : 0 < vertical q (T q) := (by norm_num : (0:ℝ) < 1/8).trans_le (hV q)
    have h := (div_lt_iff₀ (sq_pos_of_pos hv)).mp (hS q)
    rw [mul_pow]
    exact h.le
  let h := ABG4.PeriodicPropagation.taper_data_of_boundary hT hper hRange hz hV
  refine ⟨h,⟨fun x => (ABG4.TaperedGenerator.taperRoot_depth h x).2,?_,
    ABG4.TaperedGenerator.taperRoot_off_core h,?_⟩⟩
  · intro x
    simpa only [ABG4.TaperedGenerator.epsilon,neg_mul] using (ABG4.TaperedGenerator.taperRoot_depth h x).1
  · intro k x y
    change |ABG4.RoundedGenerator.triangleHeight _ k x -
      ABG4.RoundedGenerator.triangleHeight _ k y| ≤ (Certificate.slope : ℝ)*dist x y
    have htriangle := ABG4.FacetSlopes.r42_rounded_triangle_slope_from_phase_jet
      hT hper hRange hz hV hRatio k x y
    simpa only [show (Certificate.slope : ℝ) = 13/16 by norm_num [Certificate.slope]] using htriangle

/-- At a signed fine bracket, the same real root was already selected by
the parent slab. The bracket is consequently a real enclosure of that root. -/
theorem real_midpoint_bracket (c p : Candidate) {B : Fixed precision}
    (hc : ABG4.FixedR42MixedBudget.PointGuard c p B)
    {C : Set Phase} {m : ℝ} (hs : Slab C (q48 p.cell.lo) (q48 p.cell.hi) m)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (hC : ABG4.MaterializedPhase256.center c.cell.i c.cell.j ∈ C)
    (ht : T (ABG4.MaterializedPhase256.center c.cell.i c.cell.j) ∈
      Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    T (ABG4.MaterializedPhase256.center c.cell.i c.cell.j) ∈
      Icc (q48 c.cell.mlo : ℝ) (q48 c.cell.mhi) := by
  obtain ⟨hd,hlo,hcz,⟨hl,hm,_hh,hL,hU⟩,hlc,huc,_⟩ := hc
  let q := center c.cell.i c.cell.j
  have H (z : ℤ) (hL : c.cell.lo ≤ z) :
      (endpointValue c.cell (jetAt c) (Lower c) z).Has (G q (q48 z : ℝ)) := by
    have hZ : (exact48 (z-c.cell.z)).Has ((q48 z : ℝ)-q48 c.cell.z) := by
      rw [← q48_difference]
      exact exact48_sound _
    simpa only [endpointValue,add_zero,Prod.mk.eta,raw_zero] using
      rawFixed_sound c.cell (jetAt c) (Lower c) (jetGuard_sound c (hlo.trans hcz).le hd.1 hd.2.2)
        (expGuard_sound hlo.le hd.2.1) (q48_strictMono.monotone hcz.le)
        zero zeroFixed_sound zeroFixed_sound hZ (q48_strictMono.monotone hL)
  have Glo : G q (q48 c.cell.mlo : ℝ) < 0 := by
    have h := (H _ hl).2.trans_lt (show ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mlo).hi : ℝ) < 0
      by exact_mod_cast hL)
    exact (mul_lt_mul_iff_of_pos_right (denom_real_pos _)).mp (by simpa only [zero_mul] using h)
  have Ghi : 0 < G q (q48 c.cell.mhi : ℝ) := by
    have h := (show (0:ℝ) < ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mhi).lo : ℝ)
        by exact_mod_cast hU).trans_le (H _ (hl.trans hm)).1
    exact (mul_pos_iff_of_pos_right (denom_real_pos _)).mp h
  have hcont := continuous_iff_continuousAt.mpr (fun z => (vertical_deriv q z).continuousAt)
  obtain ⟨t,hmem,hGt⟩ := intermediate_value_Icc (q48_strictMono.monotone hm) hcont.continuousOn ⟨Glo.le,Ghi.le⟩
  have ht' : t ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) :=
    ⟨(q48_strictMono.monotone hlc).trans hmem.1,hmem.2.trans (q48_strictMono.monotone huc)⟩
  have he := (hs.mono hC).injOn ht ht' ((hz q).trans hGt.symm)
  exact he.symm ▸ hmem

/-- The fine midpoint result for every actual sample, with the row and
column determined from the checked enumeration. -/
theorem midpoint_bracket_from_catalog (K : Catalog) {T : Phase → ℝ}
    (hz : ∀ q, G q (T q) = 0) (ht : FoldedHeight K T)
    {i total samples} (hi : i < 256) (hc : CheckedRow i samples total)
    (ha : ∀ s ∈ samples, let p := foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi)
    (s : Sample) (hmem : s ∈ samples) :
    T (ABG4.MaterializedPhase256.center s.input.cell.i s.input.cell.j) ∈
      Icc (q48 s.input.cell.mlo : ℝ) (q48 s.input.cell.mhi) := by
  let q := center s.input.cell.i s.input.cell.j
  have hM : index s ∈ samples.map index := List.mem_map.mpr ⟨s,hmem,rfl⟩
  rw [hc.indices] at hM
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hM
  have he₁ : s.input.cell.i = i := (congrArg Prod.fst he).symm
  have he₂ : s.input.cell.j = j := (congrArg Prod.snd he).symm
  have hj' : s.input.cell.j < 256 := he₂ ▸ List.mem_range.mp hj
  have hq : q ∈ parentTile (i/2) (s.input.cell.j/2) := by
    have mid (k : ℕ) : middle radius k ∈ tile radius k := by
      simp only [tile,cut,middle,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith [radius_pos]
    change center s.input.cell.i s.input.cell.j ∈ _
    rw [he₁,center_eq_middle]
    exact ⟨ABG4.R42MixedQuadrature.tile_subset_parent _ (mid _),
      ABG4.R42MixedQuadrature.tile_subset_parent _ (mid _)⟩
  have hSlab := folded_parent_slab (candidate K) (fun _ a _ b => get_index K a b)
    (catalog_geometry K) (show i/2 < 128 by omega) (show s.input.cell.j/2 < 128 by omega)
  have hContain := ha s hmem
  exact real_midpoint_bracket _ _ (pointGuard_of_fast s _ (hc.data s hmem) (hc.points s hmem)
    hContain.1 hContain.2) hSlab hz hq (ht _ (by omega) _ (by omega) q hq)

/-- A completed numerical catalogue supplies both the entropy value and the
literal generator needed by the physical mixed layout. -/
theorem entropy_and_generator_from_catalog (K : Catalog) (S : SlopeCover K)
    (hV : ParentVertical K)
    (hh : ∀ i < 64, ∀ j < 128, ShareGuard (candidate K i j) (candidate K i ((j+1)%128)))
    (hv : ∀ i < 63, ∀ j < 128, ShareGuard (candidate K i j) (candidate K (i+1) j))
    (hfirst : ∀ j < 128, ShareGuard (candidate K 0 j) (candidate K 0 (127-j)))
    (hlast : ∀ j < 128, ShareGuard (candidate K 63 j) (candidate K 63 (127-j)))
    (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (hrows : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (ha : ∀ i < 256, ∀ s ∈ rows i, let p := foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi)
    (hm : (∑ i ∈ range 256, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision)
    (hf : (∑ i ∈ range 64, ∑ j ∈ range 128, cost (get K i j)) ≤
      (2500 : ℤ)*64*128*denom precision) :
    ∃ (T : Phase → ℝ) (h : ABG4.TaperedGenerator.PeriodicGraphData T),
      ContDiff ℝ 4 T ∧ periodMean T < -(3549/1000000 : ℝ) ∧
      (∀ q, slopeSq q (T q) < (79/100 : ℝ)^2) ∧
      (∀ i < 256, ∀ s ∈ rows i,
        T (ABG4.MaterializedPhase256.center s.input.cell.i s.input.cell.j) ∈
        Icc (q48 s.input.cell.mlo : ℝ) (q48 s.input.cell.mhi)) ∧
      GeneratorBounds (ABG4.TaperedGenerator.taperRoot h) := by
  obtain ⟨T,hT,hpos,hz,_hp,hper,href,hMean,ht⟩ :=
    ABG4.R42FoldedParentPointAttach.periodic_entropy_of_folded_certificates (candidate K)
      (fun i j => (get K i j).2) rows totals (fun _ a _ b => get_index K a b)
      (fun _ a _ b => get_checked K a b) hh hv hfirst hlast hrows ha hm hf
  have hver := vertical_from_catalog K hV hper ht
  have hs := slope_from_cover K S hz hper href ht
  obtain ⟨h,hBounds⟩ := generator_of_graph hT.continuous hper hpos hz hver hs
  exact ⟨T,h,hT,hMean,hs,fun i hi s hmem =>
    midpoint_bracket_from_catalog K hz ht hi (hrows i hi) (ha i hi) s hmem,hBounds⟩

end

#print axioms tileAt_div
#print axioms adaptive_parent_index
#print axioms slopeBlockLeaf
#print axioms slope_from_cover

end ABG4.R42CatalogAssembly

#print axioms ABG4.R42CatalogAssembly.vertical_from_catalog
#print axioms ABG4.R42CatalogAssembly.generator_of_graph
#print axioms ABG4.R42CatalogAssembly.real_midpoint_bracket
#print axioms ABG4.R42CatalogAssembly.midpoint_bracket_from_catalog
#print axioms ABG4.R42CatalogAssembly.entropy_and_generator_from_catalog

#print axioms ABG4.R42CatalogAssembly.fine_parent_index
#print axioms ABG4.R42CatalogAssembly.fine_containment_of_indexed
