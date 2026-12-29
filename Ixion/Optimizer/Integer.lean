import Std

namespace Ixion.Integer

abbrev Word := BitVec 32
abbrev Env := Nat → Word

inductive Op where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

/-- The JVM raises an arithmetic exception on integer division or remainder
    by zero. None represents that outcome, including in a child expression. -/
def run (op : Op) (x y : Word) : Option Word :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x.sdiv y)
  | .rem => if y = 0 then none else some (x.srem y)

inductive Expr where
  | lit (x : Word)
  | var (id : Nat)
  | neg (a : Expr)
  | bin (op : Op) (a b : Expr)
  deriving DecidableEq, Repr

def eval (ρ : Env) : Expr → Option Word
  | .lit x => some x
  | .var i => some (ρ i)
  | .neg a => (eval ρ a).map Neg.neg
  | .bin op a b => do run op (← eval ρ a) (← eval ρ b)

def nodes : Expr → Nat
  | .lit _ | .var _ => 1
  | .neg a => nodes a + 1
  | .bin _ a b => nodes a + nodes b + 1

def reduceNeg : Expr → Expr
  | .lit x => .lit (-x)
  | a => .neg a

def reduceBin (op : Op) (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y =>
    match run op x y with
    | some v => .lit v
    | none => .bin op a b
  | _, _ => .bin op a b

def fold : Expr → Expr
  | .neg a => reduceNeg (fold a)
  | .bin op a b => reduceBin op (fold a) (fold b)
  | e => e

theorem eval_neg (ρ : Env) (a : Expr) :
    eval ρ (reduceNeg a) = eval ρ (.neg a) := by
  cases a <;> rfl

theorem eval_bin (ρ : Env) (op : Op) (a b : Expr) :
    eval ρ (reduceBin op a b) = eval ρ (.bin op a b) := by
  unfold reduceBin
  split
  · split
    · simp_all [eval]
    · rfl
  · rfl

theorem fold_correct (ρ : Env) (e : Expr) : eval ρ (fold e) = eval ρ e := by
  induction e <;> simp_all only [fold, eval_neg, eval_bin, eval]

theorem fold_size (e : Expr) : nodes (fold e) ≤ nodes e := by
  induction e with
  | lit | var => exact Nat.le_refl _
  | neg a ih =>
    rw [fold, nodes]
    unfold reduceNeg
    split <;> simp [nodes] <;> omega
  | bin op a b ha hb =>
    rw [fold, nodes]
    unfold reduceBin
    split
    · split <;> simp [nodes] <;> omega
    · simp [nodes]
      omega

theorem div_zero (x : Word) :
    fold (.bin .div (.lit x) (.lit 0)) = .bin .div (.lit x) (.lit 0) := by
  simp [fold, reduceBin, run]

theorem rem_zero (x : Word) :
    fold (.bin .rem (.lit x) (.lit 0)) = .bin .rem (.lit x) (.lit 0) := by
  simp [fold, reduceBin, run]

/-- For exact integer-valued Double results, narrowing clamps to these bounds.
    The two witnesses below are exact in binary64. This is not a float model. -/
def clamp (x : Int) : Int := max (-2147483648) (min 2147483647 x)

theorem addition_counterexample :
    clamp (2147483647 + 1) ≠ ((2147483647 : Word) + 1).toInt := by decide

theorem multiplication_counterexample :
    clamp (50000 * 50000) ≠ ((50000 : Word) * 50000).toInt := by decide

end Ixion.Integer
