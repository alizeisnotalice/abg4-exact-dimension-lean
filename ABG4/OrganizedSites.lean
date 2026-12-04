module

public import ABG4.PhysicalStage
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
namespace ABG4.OrganizedSites
open Set

/-- `count k` is the finite number of labels available at relative scale
`8⁻⁽ᵏ⁺¹⁾`. A parent uses a subset of this common alphabet. -/
abbrev Label (count : ℕ → ℕ) := Σ k : ℕ, Fin (count k)

abbrev Word (count : ℕ → ℕ) := List (Label count)

def level {count : ℕ → ℕ} (w : Word count) : ℕ := (w.map fun a => a.1+1).sum

@[simp] theorem level_nil {count : ℕ → ℕ} : level ([] : Word count) = 0 := rfl

@[simp] theorem level_append {count : ℕ → ℕ} (u v : Word count) : level (u ++ v) = level u + level v := by
  simp only [level, List.map_append, List.sum_append]

@[simp] theorem level_singleton {count : ℕ → ℕ} (a : Label count) : level [a] = a.1+1 := by
  simp [level]

theorem length_le_level {count : ℕ → ℕ} (w : Word count) : w.length ≤ level w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    change w.length+1 ≤ a.1+1+level w
    omega

theorem label_level_le {count : ℕ → ℕ} {w : Word count} {a : Label count} (ha : a ∈ w) :
    a.1+1 ≤ level w := by
  induction w with
  | nil => cases ha
  | cons b w ih =>
    change a.1+1 ≤ b.1+1+level w
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

/-- Only finitely many addresses have width at least `8⁻ᴺ`, including when
the available alphabet grows without bound as relative widths decrease. -/
theorem finite_words_bounded_level (count : ℕ → ℕ) (N : ℕ) :
    {w : Word count | level w ≤ N}.Finite := by
  let S : Set (Label count) := {a | a.1 < N}
  have hS : S.Finite := by
    let f : (Σ k : Fin N, Fin (count k.val)) → Label count := fun a => ⟨a.1.val, a.2⟩
    apply (finite_range f).subset
    rintro ⟨k, a⟩ hk
    exact ⟨⟨⟨k, hk⟩, a⟩, rfl⟩
  let _ : Finite S := hS.to_subtype
  apply ((List.finite_length_le S N).image (List.map Subtype.val)).subset
  intro w hw
  have hw' : ∀ a ∈ w, a ∈ S := by
    intro a ha
    exact Nat.lt_of_succ_le ((label_level_le ha).trans hw)
  refine ⟨w.attachWith (· ∈ S) hw', ?_, List.attachWith_map_subtype_val hw'⟩
  change (w.attachWith (· ∈ S) hw').length ≤ N
  rw [List.length_attachWith]
  exact (length_le_level w).trans hw

/-- An address is valid if it is the root or is obtained by adjoining an
allowed child label to a valid address. -/
inductive Valid {count : ℕ → ℕ} (allowed : Word count → Label count → Prop) : Word count → Prop where
  | root : Valid allowed []
  | child {w a} : Valid allowed w → allowed w a → Valid allowed (w ++ [a])

structure Rules (count : ℕ → ℕ) where
  allowed : Word count → Label count → Prop
  noTerminal : ∀ w, Valid allowed w → ∃ a, allowed w a

namespace Rules

variable {count : ℕ → ℕ} (R : Rules count)

abbrev Address := {w : Word count // Valid R.allowed w}

def root : R.Address := ⟨[], .root⟩

def extend (w : R.Address) {a : Label count} (ha : R.allowed w.val a) : R.Address :=
  ⟨w.val ++ [a], .child w.property ha⟩

theorem finite_addresses_bounded_level (N : ℕ) :
    {w : R.Address | level w.val ≤ N}.Finite :=
  (finite_words_bounded_level count N).preimage Subtype.val_injective.injOn

private noncomputable def path : ℕ → R.Address
  | 0 => R.root
  | n+1 => R.extend (path n) (R.noTerminal _ (path n).property).choose_spec

private theorem path_level_strict : StrictMono (fun n => level (R.path n).val) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change level (R.path n).val < level ((R.path n).val ++ [_])
  simp only [level_append, level_singleton]
  omega

instance address_infinite : Infinite R.Address :=
  Infinite.of_injective R.path (fun _ _ eq => R.path_level_strict.injective (congrArg (level ∘ Subtype.val) eq))

/-- Physical width orders the sites, with a canonical address code used
only to resolve ties at equal widths. -/
def key (w : R.Address) : ℕ ×ₗ ℕ := toLex (level w.val, Encodable.encode w.val)

theorem key_injective : Function.Injective R.key := by
  intro u v h
  apply Subtype.ext
  apply Encodable.encode_injective
  exact congrArg Prod.snd (toLex.injective h)

theorem key_lt_of_level_lt {u v : R.Address} (h : level u.val < level v.val) : R.key u < R.key v :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem level_le_of_key_lt {u v : R.Address} (h : R.key u < R.key v) : level u.val ≤ level v.val := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem before_finite (w : R.Address) : {v | R.key v < R.key w}.Finite :=
  (R.finite_addresses_bounded_level (level w.val)).subset fun _ hv => R.level_le_of_key_lt hv

noncomputable def before (w : R.Address) : Finset R.Address := (R.before_finite w).toFinset

@[simp] private theorem mem_before {u v : R.Address} : u ∈ R.before v ↔ R.key u < R.key v :=
  (R.before_finite v).mem_toFinset

/-- Each site has a finite rank because every site of at least its width
lies at one of finitely many octadic levels and addresses. -/
noncomputable def rank (w : R.Address) : ℕ := (R.before w).card

theorem rank_lt_of_key_lt {u v : R.Address} (h : R.key u < R.key v) : R.rank u < R.rank v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    exact (R.mem_before).mpr ((R.mem_before.mp hw).trans h)
  · intro he
    have hu : u ∈ R.before v := R.mem_before.mpr h
    exact lt_irrefl _ (R.mem_before.mp (he.symm ▸ hu))

theorem rank_injective : Function.Injective R.rank := by
  intro u v h
  rcases lt_trichotomy (R.key u) (R.key v) with hu | he | hv
  · exact ((R.rank_lt_of_key_lt hu).ne h).elim
  · exact R.key_injective he
  · exact ((R.rank_lt_of_key_lt hv).ne h.symm).elim

theorem rank_lt_iff_key_lt {u v : R.Address} : R.rank u < R.rank v ↔ R.key u < R.key v := by
  constructor
  · intro h
    rcases lt_trichotomy (R.key u) (R.key v) with hu | he | hv
    · exact hu
    · exact (h.ne (congrArg R.rank (R.key_injective he))).elim
    · exact (asymm h (R.rank_lt_of_key_lt hv)).elim
  · exact R.rank_lt_of_key_lt

noncomputable def rankOrder : ℕ ≃o Set.range R.rank := by
  let _ : Infinite (Set.range R.rank) := Infinite.of_injective
    (Equiv.ofInjective R.rank R.rank_injective) (Equiv.injective _)
  exact Nat.Subtype.orderIsoOfNat _

/-- Enumeration of every valid address in order of decreasing width. -/
noncomputable def enumeration : ℕ ≃ R.Address :=
  R.rankOrder.toEquiv.trans (Equiv.ofInjective R.rank R.rank_injective).symm

noncomputable def index (w : R.Address) : ℕ := R.enumeration.symm w

@[simp] theorem index_enumeration (n : ℕ) : R.index (R.enumeration n) = n := R.enumeration.symm_apply_apply n

@[simp] theorem enumeration_index (w : R.Address) : R.enumeration (R.index w) = w := R.enumeration.apply_symm_apply w

private theorem rank_enumeration (n : ℕ) : R.rank (R.enumeration n) = (R.rankOrder n).val :=
  Equiv.apply_ofInjective_symm R.rank_injective _

theorem enumeration_lt_iff_key_lt {m n : ℕ} : m < n ↔ R.key (R.enumeration m) < R.key (R.enumeration n) := by
  rw [← R.rank_lt_iff_key_lt, R.rank_enumeration, R.rank_enumeration]
  exact R.rankOrder.lt_iff_lt.symm

theorem index_lt_iff_key_lt {u v : R.Address} : R.index u < R.index v ↔ R.key u < R.key v := by
  rw [R.enumeration_lt_iff_key_lt, R.enumeration_index, R.enumeration_index]

theorem enumeration_level_monotone : Monotone (fun n => level (R.enumeration n).val) := by
  intro n m h
  rcases h.eq_or_lt with rfl | hs
  · exact le_rfl
  · exact R.level_le_of_key_lt (R.enumeration_lt_iff_key_lt.mp hs)

/-- A physical width cutoff is an initial segment of the enumeration.
In particular it includes every site tied at its last retained level. -/
theorem exists_level_cutoff (N : ℕ) :
    ∃ k, ∀ n, n < k ↔ level (R.enumeration n).val ≤ N := by
  have hf : {n : ℕ | level (R.enumeration n).val ≤ N}.Finite :=
    (R.finite_addresses_bounded_level N).preimage R.enumeration.injective.injOn
  have hout : ∃ n, N < level (R.enumeration n).val := by
    by_contra! hn
    exact (Set.infinite_univ : (univ : Set ℕ).Infinite) (hf.subset fun n _ => hn n)
  refine ⟨Nat.find hout, fun n => ⟨fun h => le_of_not_gt (Nat.find_min hout h), ?_⟩⟩
  intro hn
  by_contra! hk
  exact not_lt_of_ge hn ((Nat.find_spec hout).trans_le (R.enumeration_level_monotone hk))

theorem enumeration_zero : R.enumeration 0 = R.root := by
  by_contra h
  have hn : (R.enumeration 0).val ≠ [] := fun e => h (Subtype.ext e)
  have hp : 0 < level (R.enumeration 0).val := by
    have := length_le_level (R.enumeration 0).val
    have : 0 < (R.enumeration 0).val.length := List.length_pos_of_ne_nil hn
    omega
  have hkey : R.key R.root < R.key (R.enumeration 0) := R.key_lt_of_level_lt hp
  have := R.index_lt_iff_key_lt.mpr hkey
  simp at this

end Rules

namespace Valid

variable {count : ℕ → ℕ} {allowed : Word count → Label count → Prop}

theorem last_split {w : Word count} (h : Valid allowed w) (hne : w ≠ []) :
    ∃ u a, w = u ++ [a] ∧ Valid allowed u ∧ allowed u a := by
  cases h with
  | root => exact (hne rfl).elim
  | child hu ha => exact ⟨_, _, rfl, hu, ha⟩

theorem append_singleton_iff {w : Word count} {a : Label count} :
    Valid allowed (w ++ [a]) ↔ Valid allowed w ∧ allowed w a := by
  constructor
  · intro h
    obtain ⟨u, b, eq, hu, hb⟩ := h.last_split (by simp)
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
    exact ⟨hu, hb⟩
  · exact fun ⟨hw, ha⟩ => .child hw ha

theorem of_prefix {u v : Word count} (p : u <+: v) (hv : Valid allowed v) : Valid allowed u := by
  obtain ⟨s, rfl⟩ := p
  induction s using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton s a ih =>
    apply ih
    rw [← List.append_assoc] at hv
    exact (append_singleton_iff.mp hv).1

theorem dropLast {w : Word count} (h : Valid allowed w) : Valid allowed w.dropLast := by
  cases h with
  | root => exact .root
  | child hu ha => simpa using hu

end Valid

theorem level_le_of_prefix {count : ℕ → ℕ} {u v : Word count} (h : u <+: v) : level u ≤ level v := by
  obtain ⟨s, rfl⟩ := h
  simp

theorem level_lt_of_proper_prefix {count : ℕ → ℕ} {u v : Word count} (h : u <+: v) (hne : u ≠ v) :
    level u < level v := by
  obtain ⟨s, rfl⟩ := h
  have hs : s ≠ [] := by rintro rfl; exact hne (List.append_nil _).symm
  have hlen := List.length_pos_of_ne_nil hs
  have hlevel := length_le_level s
  rw [level_append]
  omega

namespace Rules

variable {count : ℕ → ℕ} (R : Rules count)

theorem index_le_of_prefix {u v : R.Address} (h : u.val <+: v.val) : R.index u ≤ R.index v := by
  by_cases e : u = v
  · simp [e]
  · have hne : u.val ≠ v.val := fun hv => e (Subtype.ext hv)
    exact (R.index_lt_iff_key_lt.mpr (R.key_lt_of_level_lt (level_lt_of_proper_prefix h hne))).le

def parent (w : R.Address) : R.Address := ⟨w.val.dropLast, w.property.dropLast⟩

@[simp] theorem parent_extend (w : R.Address) {a : Label count} (ha : R.allowed w.val a) :
    R.parent (R.extend w ha) = w := by
  apply Subtype.ext
  simp [parent, extend]

theorem exists_parent_child (w : R.Address) (hw : w ≠ R.root) :
    ∃ (a : Label count) (ha : R.allowed (R.parent w).val a), w = R.extend (R.parent w) ha := by
  have hne : w.val ≠ [] := fun e => hw (Subtype.ext e)
  let a := w.val.getLast hne
  have eq : (R.parent w).val ++ [a] = w.val := List.dropLast_append_getLast hne
  have hallowed := (Valid.append_singleton_iff.mp (eq.symm ▸ w.property)).2
  exact ⟨a, hallowed, Subtype.ext eq.symm⟩

theorem parent_before {w : R.Address} (hw : w ≠ R.root) : R.index (R.parent w) < R.index w := by
  obtain ⟨a, ha, h⟩ := R.exists_parent_child w hw
  apply R.index_lt_iff_key_lt.mpr
  apply R.key_lt_of_level_lt
  have e := congrArg Subtype.val h
  change w.val = (R.parent w).val ++ [a] at e
  rw [e, level_append, level_singleton]
  omega

theorem enumeration_ne_root {n : ℕ} (hn : 0 < n) : R.enumeration n ≠ R.root := by
  intro e
  rw [← R.enumeration_zero] at e
  exact hn.ne' (R.enumeration.injective e)

theorem index_pos {w : R.Address} (hw : w ≠ R.root) : 0 < R.index w := by
  apply Nat.pos_of_ne_zero
  intro e
  exact hw (by rw [← R.enumeration_index w, e, R.enumeration_zero])

/-- An earlier non-parent site between a parent and its child in the
physical order is in neither of their two ancestor relations with the child. -/
theorem intervening_incomparable {n j : ℕ}
    (hparent : R.index (R.parent (R.enumeration n)) < j) (hjn : j < n) :
    ¬ (R.enumeration j).val <+: (R.enumeration n).val ∧
      ¬ (R.enumeration n).val <+: (R.enumeration j).val := by
  constructor
  · intro hp
    let w := R.enumeration n
    let u := R.enumeration j
    obtain ⟨a, ha, he⟩ := R.exists_parent_child w (R.enumeration_ne_root (by omega))
    have he' := congrArg Subtype.val he
    change w.val = (R.parent w).val ++ [a] at he'
    have hlt : u.val.length < w.val.length := by
      apply hp.length_le.lt_of_ne
      intro len_eq
      have eq : u = w := Subtype.ext (hp.eq_of_length len_eq)
      exact hjn.ne (R.enumeration.injective eq)
    have parentPrefix : (R.parent w).val <+: w.val := ⟨[a], he'.symm⟩
    have hlen : u.val.length ≤ (R.parent w).val.length := by
      rw [he', List.length_append, List.length_singleton] at hlt
      omega
    have hindex := R.index_le_of_prefix (List.prefix_of_prefix_length_le hp parentPrefix hlen)
    change R.index u ≤ R.index (R.parent (R.enumeration n)) at hindex
    rw [show R.index u = j from R.index_enumeration j] at hindex
    exact (not_le_of_gt hparent) hindex
  · intro hp
    have hindex := R.index_le_of_prefix hp
    rw [R.index_enumeration, R.index_enumeration] at hindex
    exact (not_le_of_gt hjn) hindex

end Rules

private theorem List.prefix_or_diverge {α : Type*} (u v : List α) :
    u <+: v ∨ v <+: u ∨ ∃ w a b us vs, a ≠ b ∧ u = w ++ [a] ++ us ∧ v = w ++ [b] ++ vs := by
  induction u generalizing v with
  | nil => exact Or.inl List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b v =>
      by_cases he : a = b
      · subst b
        rcases ih v with hp | hp | ⟨w, aa, bb, us, vs, hn, hu, hv⟩
        · obtain ⟨s, hs⟩ := hp
          exact Or.inl ⟨s, congrArg (List.cons a) hs⟩
        · obtain ⟨s, hs⟩ := hp
          exact Or.inr (Or.inl ⟨s, congrArg (List.cons a) hs⟩)
        · exact Or.inr (Or.inr ⟨a :: w, aa, bb, us, vs, hn, congrArg (List.cons a) hu,
            congrArg (List.cons a) hv⟩)
      · exact Or.inr (Or.inr ⟨[], a, b, u, v, he, rfl, rfl⟩)

/-- Local containment and separation of the children of any one site. -/
structure Windows {count : ℕ → ℕ} (R : Rules count) (X : Type*) where
  window : R.Address → Set X
  child_subset : ∀ (w : R.Address) (a) (ha : R.allowed w.val a), window (R.extend w ha) ⊆ window w
  sibling_disjoint : ∀ (w : R.Address) (a b) (ha : R.allowed w.val a) (hb : R.allowed w.val b),
    a ≠ b → Disjoint (window (R.extend w ha)) (window (R.extend w hb))

namespace Windows

variable {count : ℕ → ℕ} {R : Rules count} {X : Type*} (W : Windows R X)

private theorem nested_suffix (u : R.Address) (s : Word count) (h : Valid R.allowed (u.val ++ s)) :
    W.window ⟨u.val ++ s, h⟩ ⊆ W.window u := by
  induction s using List.reverseRecOn with
  | nil =>
    have eq : (⟨u.val ++ [], h⟩ : R.Address) = u := Subtype.ext (List.append_nil _)
    rw [eq]
  | append_singleton s a ih =>
    have hs : Valid R.allowed ((u.val ++ s) ++ [a]) := by simpa only [List.append_assoc] using h
    obtain ⟨hp, ha⟩ := Valid.append_singleton_iff.mp hs
    let v : R.Address := ⟨u.val ++ s, hp⟩
    have eq : (⟨u.val ++ (s ++ [a]), h⟩ : R.Address) = R.extend v ha :=
      Subtype.ext (List.append_assoc _ _ _).symm
    rw [eq]
    exact (W.child_subset v a ha).trans (ih hp)

theorem nested_of_prefix {u v : R.Address} (hp : u.val <+: v.val) : W.window v ⊆ W.window u := by
  obtain ⟨s, hs⟩ := hp
  have hv : Valid R.allowed (u.val ++ s) := hs.symm ▸ v.property
  have h : (⟨u.val ++ s, hv⟩ : R.Address) = v := Subtype.ext hs
  simpa only [h] using W.nested_suffix u s hv

/-- Incomparable addresses separate in the windows of the first distinct
children of their common ancestor. -/
theorem incomparable_disjoint {u v : R.Address}
    (hu : ¬ u.val <+: v.val) (hv : ¬ v.val <+: u.val) : Disjoint (W.window u) (W.window v) := by
  obtain ⟨w, a, b, s, t, hab, he, hf⟩ :=
    ((List.prefix_or_diverge u.val v.val).resolve_left hu).resolve_left hv
  have pu : w ++ [a] <+: u.val := ⟨s, he.symm⟩
  have pv : w ++ [b] <+: v.val := ⟨t, hf.symm⟩
  obtain ⟨hw, ha⟩ := Valid.append_singleton_iff.mp (Valid.of_prefix pu u.property)
  obtain ⟨_, hb⟩ := Valid.append_singleton_iff.mp (Valid.of_prefix pv v.property)
  let parent : R.Address := ⟨w, hw⟩
  exact (W.sibling_disjoint parent a b ha hb hab).mono
    (W.nested_of_prefix (u := R.extend parent ha) pu) (W.nested_of_prefix (u := R.extend parent hb) pv)

theorem intervening_disjoint {n j : ℕ} (hparent : R.index (R.parent (R.enumeration n)) < j) (hjn : j < n) :
    Disjoint (W.window (R.enumeration j)) (W.window (R.enumeration n)) :=
  W.incomparable_disjoint (R.intervening_incomparable hparent hjn).1 (R.intervening_incomparable hparent hjn).2

end Windows

open Harmonic ABG4.PhysicalStage ABG4.SixFaces

/-- The relative frame stored with a child uses the exact octadic label
and the parent's reference coordinates. -/
structure Layout {count : ℕ → ℕ} (R : Rules count) where
  childChart : Word count → Label count → OctadicPlacement
  exponent : ∀ w a, (childChart w a).exponent = a.1+1

namespace Layout

variable {count : ℕ → ℕ} {R : Rules count} (L : Layout R)

noncomputable def localAt (w : R.Address) : OctadicPlacement :=
  w.val.getLast?.elim OctadicPlacement.unit (fun a => L.childChart w.val.dropLast a)

@[simp] theorem localAt_extend (w : R.Address) {a : Label count} (ha : R.allowed w.val a) :
    L.localAt (R.extend w ha) = L.childChart w.val a := by
  simp [localAt, Rules.extend]

/-- The abstract addresses produce the actual parent-index and local
placement inputs of the physical stage construction. -/
noncomputable def numbered : PlacedTree where
  parent := fun n => R.index (R.parent (R.enumeration n))
  earlier := fun n hn => by simpa only [R.index_enumeration] using R.parent_before (R.enumeration_ne_root hn)
  localPlacement := fun n => L.localAt (R.enumeration n)
  properScale := fun n hn => by
    obtain ⟨a, ha, h⟩ := R.exists_parent_child (R.enumeration n) (R.enumeration_ne_root hn)
    rw [h, L.localAt_extend, L.exponent]
    omega

theorem numbered_site_extend (w : R.Address) {a : Label count} (ha : R.allowed w.val a) :
    L.numbered.site (R.index (R.extend w ha)) =
      ⟨(L.numbered.site (R.index w)).placement.child (L.childChart w.val a),
        (L.numbered.site (R.index w)).generation+1⟩ := by
  have hne : R.extend w ha ≠ R.root := by
    intro e
    have e' : w.val ++ [a] = [] := congrArg Subtype.val e
    simp at e'
  rw [L.numbered.site_step (R.index_pos hne)]
  simp only [numbered, R.enumeration_index, R.parent_extend, L.localAt_extend]

/-- The composed placement exponent is the sum along the address, and
the symbolic generation is exactly the address depth. -/
theorem site_metrics (w : R.Address) :
    (L.numbered.site (R.index w)).placement.exponent = level w.val ∧
    (L.numbered.site (R.index w)).generation = w.val.length := by
  rcases w with ⟨w, hw⟩
  induction hw with
  | root =>
    have iz : R.index R.root = 0 := by rw [← R.enumeration_zero, R.index_enumeration]
    change (L.numbered.site (R.index R.root)).placement.exponent = 0 ∧
      (L.numbered.site (R.index R.root)).generation = 0
    rw [iz, PlacedTree.site_zero]
    exact ⟨rfl, rfl⟩
  | @child w a hw ha ih =>
    let u : R.Address := ⟨w, hw⟩
    change (L.numbered.site (R.index (R.extend u ha))).placement.exponent = level (w ++ [a]) ∧
      (L.numbered.site (R.index (R.extend u ha))).generation = (w ++ [a]).length
    rw [L.numbered_site_extend u ha]
    change (L.numbered.site (R.index u)).placement.exponent + (L.childChart w a).exponent = _ ∧
      (L.numbered.site (R.index u)).generation + 1 = _
    rw [L.exponent, ih.1, ih.2, level_append, level_singleton, List.length_append, List.length_singleton]
    exact ⟨rfl, rfl⟩

theorem physical_exponent_monotone : Monotone (fun n => (L.numbered.site n).placement.exponent) := by
  intro n m h
  have e (i : ℕ) := (L.site_metrics (R.enumeration i)).1
  simp only [R.index_enumeration] at e
  change (L.numbered.site n).placement.exponent ≤ (L.numbered.site m).placement.exponent
  rw [e, e]
  exact R.enumeration_level_monotone h

theorem exists_physical_cutoff (N : ℕ) :
    ∃ k, ∀ n, n < k ↔ (L.numbered.site n).placement.exponent ≤ N := by
  obtain ⟨k, hk⟩ := R.exists_level_cutoff N
  refine ⟨k, fun n => ?_⟩
  have e := (L.site_metrics (R.enumeration n)).1
  rw [R.index_enumeration] at e
  rw [e]
  exact hk n

noncomputable def window (w : R.Address) : Set (Ambient 3) :=
  siteWindow (L.numbered.site (R.index w))

theorem window_extend (w : R.Address) {a : Label count} (ha : R.allowed w.val a) :
    L.window (R.extend w ha) =
      (L.numbered.site (R.index w)).placement.chart '' ((L.childChart w.val a).chart '' horizontalPyramid) := by
  simp only [window, siteWindow, L.numbered_site_extend, OctadicPlacement.child_chart_image]

/-- Only local facet and sibling checks remain at each parent. The
profile of each parent is chosen by its symbolic generation. -/
structure Geometry (p : ℝ) (positive : CapProfile) where
  facets : ∀ (w : R.Address) (a : Label count), R.allowed w.val a →
    LocalFacetGeometry (profileAt p positive w.val.length) (L.childChart w.val a)
  siblings : ∀ (w : R.Address) (a b : Label count), R.allowed w.val a → R.allowed w.val b → a ≠ b →
    Disjoint ((L.childChart w.val a).chart '' horizontalPyramid) ((L.childChart w.val b).chart '' horizontalPyramid)

variable {L} {p : ℝ} {positive : CapProfile}

noncomputable def Geometry.windows (G : L.Geometry p positive) : Windows R (Ambient 3) where
  window := L.window
  child_subset := by
    intro w a ha
    rw [L.window_extend w ha]
    exact image_mono (G.facets w a ha).nested
  sibling_disjoint := by
    intro w a b ha hb hne
    rw [L.window_extend w ha, L.window_extend w hb]
    exact disjoint_image_of_injective (L.numbered.site (R.index w)).placement.chart.injective
      (G.siblings w a b ha hb hne)

/-- The local checks imply the global incidence conditions used in
the physical stage theorem. -/
theorem Geometry.facetIncidence (G : L.Geometry p positive) : FacetIncidence p positive L.numbered := by
  apply FacetIncidence.of_local_geometry
  · intro n hn
    let w := R.enumeration n
    let childData := R.exists_parent_child w (R.enumeration_ne_root hn)
    let a := childData.choose
    let ha := childData.choose_spec.choose
    have he : w = R.extend (R.parent w) ha := childData.choose_spec.choose_spec
    change LocalFacetGeometry (profileAt p positive (L.numbered.site (R.index (R.parent w))).generation)
      (L.localAt w)
    rw [(L.site_metrics (R.parent w)).2]
    have hl : L.localAt w = L.childChart (R.parent w).val a :=
      (congrArg L.localAt he).trans (L.localAt_extend _ ha)
    rw [hl]
    exact G.facets (R.parent w) a ha
  · intro n j hp hj
    have h : Disjoint (L.window (R.enumeration j)) (L.window (R.enumeration n)) :=
      G.windows.intervening_disjoint hp hj
    simpa only [window, R.index_enumeration] using h

end Layout
end ABG4.OrganizedSites
