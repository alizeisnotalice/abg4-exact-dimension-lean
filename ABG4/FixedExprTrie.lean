module

public import Mathlib.Data.Nat.Bits

@[expose] public section

namespace ABG4.FixedExprCertificate

/-- Persistent table with binary paths, so kernel lookup and insertion only
inspect a logarithmic number of constructors. -/
inductive Trie (α : Type) where
  | empty
  | node (value : Option α) (left right : Trie α)

def Trie.get {α : Type} : List Bool → Trie α → Option α
  | _, .empty => none
  | [], .node value _ _ => value
  | false :: key, .node _ left _ => Trie.get key left
  | true :: key, .node _ _ right => Trie.get key right

def Trie.set {α : Type} (a : α) : List Bool → Trie α → Trie α
  | [], .empty => .node (some a) .empty .empty
  | [], .node _ L R => .node (some a) L R
  | false :: key, .empty => .node none (Trie.set a key .empty) .empty
  | false :: key, .node v L R => .node v (Trie.set a key L) R
  | true :: key, .empty => .node none .empty (Trie.set a key .empty)
  | true :: key, .node v L R => .node v L (Trie.set a key R)

theorem Trie.get_set {α : Type} (a : α) (k j : List Bool) (T : Trie α) :
    (T.set a k).get j = if j = k then some a else T.get j := by
  induction k generalizing j T with
  | nil =>
    cases T <;> cases j with
    | nil => rfl
    | cons b bs => cases b <;> simp [Trie.get, Trie.set]
  | cons b bs ih =>
    cases b <;> cases T <;> cases j with
    | nil => rfl
    | cons c cs => cases c <;> simp [Trie.get, Trie.set, ih]

structure Table (α : Type) where
  size : ℕ
  tree : Trie α

def Table.empty {α : Type} : Table α := ⟨0,.empty⟩

def Table.get? {α : Type} (T : Table α) (i : ℕ) : Option α := T.tree.get i.bits

def Table.push {α : Type} (T : Table α) (x : α) : Table α :=
  ⟨T.size+1,T.tree.set x T.size.bits⟩

theorem Table.get?_push {α : Type} (T : Table α) (x : α) (i : ℕ) :
    (T.push x).get? i = if i.bits = T.size.bits then some x else T.get? i :=
  Trie.get_set x T.size.bits i.bits T.tree

private def unbits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (unbits bs)

private theorem unbits_bits (i : ℕ) : unbits i.bits = i := by
  induction i using Nat.binaryRec' with
  | zero => simp [unbits]
  | bit b k hk ih => simp [Nat.bits_append_bit _ _ hk, unbits, ih]

theorem bits_injective : Function.Injective Nat.bits := fun a b h => by
  have he := congrArg unbits h
  simpa only [unbits_bits] using he

theorem Table.get?_push_eq {α : Type} (T : Table α) (x : α) (i : ℕ) :
    (T.push x).get? i = if i = T.size then some x else T.get? i := by
  rw [Table.get?_push]
  simp only [bits_injective.eq_iff]

end ABG4.FixedExprCertificate
