import ABG4.ExprAxisDerivative
import Lean.Data.Json

open ABG4.ExprAxisDerivative ABG4.ImplicitJetInterval
open Lean (Json toJson)

/-- Child references always point to earlier entries. The table shares
structurally equal subexpressions across both coordinate directions. -/
inductive Node where
  | arg (u v z : ℕ)
  | rat (num : ℤ) (den : ℕ)
  | unary (tag : String) (a : ℕ)
  | binary (tag : String) (a b : ℕ)
deriving BEq, Hashable

def Node.json : Node → Json
  | .arg u v z => .arr #[.str "arg", toJson u, toJson v, toJson z]
  | .rat num den => .arr #[.str "rat", toJson num, toJson den]
  | .unary tag a => .arr #[.str tag, toJson a]
  | .binary tag a b => .arr #[.str tag, toJson a, toJson b]

structure Table where
  nodes : Array Node := #[]
  ids : Std.HashMap Node ℕ := {}

def intern (node : Node) : StateM Table ℕ := do
  let table ← get
  match table.ids[node]? with
  | some i => pure i
  | none =>
    let i := table.nodes.size
    set (⟨table.nodes.push node, table.ids.insert node i⟩ : Table)
    pure i

def internExpr : Expr → StateM Table ℕ
  | .arg i => intern (.arg i.u i.v i.z)
  | .rat q => intern (.rat q.num q.den)
  | .add A B => do intern (.binary "add" (← internExpr A) (← internExpr B))
  | .mul A B => do intern (.binary "mul" (← internExpr A) (← internExpr B))
  | .neg A => do intern (.unary "neg" (← internExpr A))
  | .sq A => do intern (.unary "sq" (← internExpr A))
  | .inv A => do intern (.unary "inv" (← internExpr A))
  | .log A => do intern (.unary "log" (← internExpr A))

def main : IO Unit := do
  let build : StateM Table (ℕ × ℕ) := do
    return (← internExpr (fourthExpr .u), ← internExpr (fourthExpr .v))
  let ((u,v), table) := build.run {}
  let output := Json.mkObj [("u", toJson u), ("v", toJson v),
    ("nodes", .arr (table.nodes.map Node.json))]
  IO.println output.compress
