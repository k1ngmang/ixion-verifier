import Ixion.Semantics.Checker
import Ixion.Optimizer.Boolean

namespace Ixion.Core

def notBool (a : Expr) := Expr.select a (.bool false) (.bool true)

/-- Operands are pure and total. The two XOR branches encode the truth
    table without evaluating the right operand more than once. -/
def binaryBool (op : Boolean.Op) (a b : Expr) : Expr :=
  match op with
  | .conj => andThen a b
  | .disj => orElseBool a b
  | .eq => .select a b (notBool b)
  | .xor | .ne => .select a (notBool b) b

def embedBool (ρ : Boolean.Env) : Boolean.Expr → Expr
  | .lit b => .bool b
  | .var i => .bool (ρ i)
  | .neg e => notBool (embedBool ρ e)
  | .bin op a b => binaryBool op (embedBool ρ a) (embedBool ρ b)

theorem embedBool_typed (ρ : Boolean.Env) (e : Boolean.Expr) :
    check (embedBool ρ e) .bool = true := by
  induction e with
  | bin op a b ha hb =>
    cases op <;> simp [embedBool, binaryBool, andThen, orElseBool, notBool, check, ha, hb]
  | _ => simp_all [embedBool, check, notBool]

private theorem binaryBool_correct (op : Boolean.Op) {a b : Expr} {x y : Bool}
    (ha : evaluate a = some (.bool x)) (hb : evaluate b = some (.bool y)) :
    evaluate (binaryBool op a b) = some (.bool (op.run x y)) := by
  cases op <;> cases x <;> cases y <;>
    simp [binaryBool, andThen, orElseBool, notBool, evaluate, ha, hb, Boolean.Op.run]

theorem embedBool_correct (ρ : Boolean.Env) (e : Boolean.Expr) :
    evaluate (embedBool ρ e) = some (.bool (Boolean.eval ρ e)) := by
  induction e with
  | lit | var => rfl
  | neg e ih =>
    simp only [embedBool, notBool, evaluate, ih, Boolean.eval]
    cases Boolean.eval ρ e <;> rfl
  | bin op a b ha hb => exact binaryBool_correct op ha hb

theorem rewrite_in_core (allow : Boolean.Expr → Bool) (ρ : Boolean.Env) (e : Boolean.Expr) :
    evaluate (embedBool ρ (Boolean.rewrite allow e)) = evaluate (embedBool ρ e) := by
  rw [embedBool_correct, embedBool_correct, Boolean.rewrite_correct]

/-- A pure rewrite can be used as the condition of a case even when
    its branches contain traps. Only the selected branch is evaluated. -/
theorem rewrite_condition (allow : Boolean.Expr → Bool) (ρ : Boolean.Env)
    (e : Boolean.Expr) (yes no : Expr) :
    evaluate (.select (embedBool ρ (Boolean.rewrite allow e)) yes no) =
      evaluate (.select (embedBool ρ e) yes no) := by
  simp only [evaluate, rewrite_in_core]

/-- Cancellation would lose the first failure if extended to arbitrary operands. -/
theorem unsafe_cancellation :
    evaluate (binaryBool .xor (.trap .panic) (.trap .panic)) ≠ evaluate (.bool false) := by
  decide

/-- A single hole in any operand position of the expression core. -/
inductive Context where
  | hole
  | left (op : Integer.Op) (k : Context) (b : Expr)
  | right (op : Integer.Op) (a : Expr) (k : Context)
  | condition (k : Context) (a b : Expr)
  | yes (c : Expr) (k : Context) (b : Expr)
  | no (c a : Expr) (k : Context)

def plug (e : Expr) : Context → Expr
  | .hole => e
  | .left op k b => .arith op (plug e k) b
  | .right op a k => .arith op a (plug e k)
  | .condition k a b => .select (plug e k) a b
  | .yes c k b => .select c (plug e k) b
  | .no c a k => .select c a (plug e k)

theorem context_equivalence {a b : Expr} (h : evaluate a = evaluate b) (k : Context) :
    evaluate (plug a k) = evaluate (plug b k) := by
  induction k <;> simp_all only [plug, evaluate]

theorem rewrite_context (allow : Boolean.Expr → Bool) (ρ : Boolean.Env)
    (e : Boolean.Expr) (k : Context) :
    evaluate (plug (embedBool ρ (Boolean.rewrite allow e)) k) =
      evaluate (plug (embedBool ρ e) k) :=
  context_equivalence (rewrite_in_core allow ρ e) k

theorem fold_context (ρ : Integer.Env) (e : Integer.Expr) (k : Context) :
    evaluate (plug (embed ρ (Integer.fold e)) k) = evaluate (plug (embed ρ e) k) :=
  context_equivalence (fold_in_core ρ e) k

end Ixion.Core
