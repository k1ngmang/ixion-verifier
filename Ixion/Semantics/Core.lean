import Ixion.Optimizer.Integer

namespace Ixion.Core

/-- Closed expressions after resolving names and checking Boolean case coverage. -/
inductive Ty where
  | int | bool
  deriving DecidableEq, Repr

inductive Failure where
  | panic | arithmetic
  deriving DecidableEq, Repr

inductive Expr where
  | int (v : Integer.Word)
  | bool (v : Bool)
  | trap (reason : Failure)
  | arith (op : Integer.Op) (a b : Expr)
  | select (condition yes no : Expr)
  deriving DecidableEq, Repr

/-- A trap has no normal result and may appear in any expected type.
    Both arms of a select have already been coerced to a common type. -/
inductive HasType : Expr → Ty → Prop where
  | int : HasType (.int n) .int
  | bool : HasType (.bool b) .bool
  | trap : HasType (.trap r) t
  | arith : HasType a .int → HasType b .int → HasType (.arith op a b) .int
  | select : HasType c .bool → HasType a t → HasType b t → HasType (.select c a b) t

inductive Value : Expr → Prop where
  | int : Value (.int n)
  | bool : Value (.bool b)

def compute (op : Integer.Op) (x y : Integer.Word) : Expr :=
  match Integer.run op x y with
  | some n => .int n
  | none => .trap .arithmetic

/-- Left-to-right arithmetic and selection of exactly one arm. -/
inductive Step : Expr → Expr → Prop where
  | left : Step a a' → Step (.arith op a b) (.arith op a' b)
  | right : Step b b' → Step (.arith op (.int n) b) (.arith op (.int n) b')
  | failLeft : Step (.arith op (.trap r) b) (.trap r)
  | failRight : Step (.arith op (.int n) (.trap r)) (.trap r)
  | computeInt : Step (.arith op (.int x) (.int y)) (compute op x y)
  | condition : Step c c' → Step (.select c a b) (.select c' a b)
  | failCondition : Step (.select (.trap r) a b) (.trap r)
  | yes : Step (.select (.bool true) a b) a
  | no : Step (.select (.bool false) a b) b

theorem preservation {e e' : Expr} {t : Ty} (h : HasType e t) (s : Step e e') :
    HasType e' t := by
  induction s generalizing t with
  | left _ ih =>
    cases h with
    | arith ha hb => exact .arith (ih ha) hb
  | right _ ih =>
    cases h with
    | arith ha hb => exact .arith ha (ih hb)
  | condition _ ih =>
    cases h with
    | select hc ha hb => exact .select (ih hc) ha hb
  | computeInt =>
    cases h
    unfold compute
    split
    · exact .int
    · exact .trap
  | failLeft | failRight | failCondition => exact .trap
  | yes | no => cases h; assumption

def Progress (e : Expr) := Value e ∨ (∃ r, e = .trap r) ∨ ∃ e', Step e e'

theorem progress {e : Expr} {t : Ty} (h : HasType e t) : Progress e := by
  induction h with
  | int => exact .inl .int
  | bool => exact .inl .bool
  | trap => exact .inr (.inl ⟨_, rfl⟩)
  | arith ha hb ia ib =>
    right
    right
    rcases ia with va | ⟨r, rfl⟩ | ⟨a', sa⟩
    · cases va with
      | bool => cases ha
      | int =>
        rcases ib with vb | ⟨r, rfl⟩ | ⟨b', sb⟩
        · cases vb with
          | bool => cases hb
          | int => exact ⟨_, .computeInt⟩
        · exact ⟨_, .failRight⟩
        · exact ⟨_, .right sb⟩
    · exact ⟨_, .failLeft⟩
    · exact ⟨_, .left sa⟩
  | select hc _ _ ic _ _ =>
    right
    right
    rcases ic with vc | ⟨r, rfl⟩ | ⟨c', sc⟩
    · cases vc with
      | int => cases hc
      | @bool b =>
        cases b
        · exact ⟨_, .no⟩
        · exact ⟨_, .yes⟩
    · exact ⟨_, .failCondition⟩
    · exact ⟨_, .condition sc⟩

inductive Steps : Expr → Expr → Prop where
  | refl : Steps e e
  | more : Steps a b → Step b c → Steps a c

theorem safety {e e' : Expr} {t : Ty} (typed : HasType e t) (path : Steps e e') :
    HasType e' t ∧ Progress e' := by
  induction path with
  | refl => exact ⟨typed, progress typed⟩
  | more _ step ih =>
    have h := preservation ih.1 step
    exact ⟨h, progress h⟩

theorem deterministic {a b c : Expr} (s : Step a b) (t : Step a c) : b = c := by
  induction s generalizing c <;> cases t <;> try rfl
  all_goals first
    | cases ‹Step (.int _) _›
    | cases ‹Step (.bool _) _›
    | cases ‹Step (.trap _) _›
    | grind

def andThen (a b : Expr) := Expr.select a b (.bool false)
def orElseBool (a b : Expr) := Expr.select a (.bool true) b

theorem short_and (e : Expr) : Step (andThen (.bool false) e) (.bool false) := .no
theorem short_or (e : Expr) : Step (orElseBool (.bool true) e) (.bool true) := .yes

def size : Expr → Nat
  | .int _ | .bool _ | .trap _ => 1
  | .arith _ a b => size a + size b + 1
  | .select c a b => size c + size a + size b + 1

theorem decreases {a b : Expr} (h : Step a b) : size b < size a := by
  induction h <;> simp only [size] <;> try omega
  unfold compute
  split <;> simp [size]

theorem terminates (e : Expr) (t : Ty) (h : HasType e t) :
    ∃ result, Steps e result ∧ HasType result t ∧ (Value result ∨ ∃ r, result = .trap r) := by
  suffices finish : ∀ (n : Nat) (v : Expr), size v < n → Steps e v → HasType v t →
      ∃ result, Steps e result ∧ HasType result t ∧ (Value result ∨ ∃ r, result = .trap r) from
    finish (size e + 1) e (by omega) .refl h
  intro n
  induction n with
  | zero => intro v bound; omega
  | succ n ih =>
    intro v bound path hv
    rcases progress hv with val | fail | ⟨v', step⟩
    · exact ⟨v, path, hv, .inl val⟩
    · exact ⟨v, path, hv, .inr fail⟩
    · have := decreases step
      exact ih v' (by omega) (.more path step) (preservation hv step)

end Ixion.Core
