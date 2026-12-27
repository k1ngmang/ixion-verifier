import Ixion.Semantics.Core

namespace Ixion.Core

/-- Check against an expected type after coercions have been inserted. -/
def check : Expr → Ty → Bool
  | .int _, t => decide (t = .int)
  | .bool _, t => decide (t = .bool)
  | .trap _, _ => true
  | .arith _ a b, t => decide (t = .int) && check a .int && check b .int
  | .select c a b, t => check c .bool && check a t && check b t

theorem check_sound {e : Expr} {t : Ty} (h : check e t = true) : HasType e t := by
  induction e generalizing t with
  | int =>
    simp [check] at h
    subst t
    exact .int
  | bool =>
    simp [check] at h
    subst t
    exact .bool
  | trap => exact .trap
  | arith _ _ _ ha hb =>
    simp [check] at h
    rcases h with ⟨⟨rfl, ax⟩, bx⟩
    exact .arith (ha ax) (hb bx)
  | select _ _ _ hc ha hb =>
    simp [check] at h
    exact .select (hc h.1.1) (ha h.1.2) (hb h.2)

theorem check_iff (e : Expr) (t : Ty) : check e t = true ↔ HasType e t := by
  refine ⟨check_sound, ?_⟩
  intro ht
  induction ht <;> simp_all [check]

/-- A direct interpreter. none means a dynamic type error. Traps propagate
    as ordinary terminal outcomes and suppress evaluation of later operands. -/
def evaluate : Expr → Option Expr
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .trap r => some (.trap r)
  | .arith op a b =>
    match evaluate a with
    | some (.trap r) => some (.trap r)
    | some (.int x) =>
      match evaluate b with
      | some (.trap r) => some (.trap r)
      | some (.int y) => some (compute op x y)
      | _ => none
    | _ => none
  | .select c a b =>
    match evaluate c with
    | some (.trap r) => some (.trap r)
    | some (.bool v) => if v then evaluate a else evaluate b
    | _ => none

theorem evaluate_step {a b : Expr} (s : Step a b) : evaluate a = evaluate b := by
  induction s with
  | computeInt =>
    simp only [evaluate]
    unfold compute
    split <;> rfl
  | _ => simp_all [evaluate]

theorem evaluate_steps {a b : Expr} (s : Steps a b) : evaluate a = evaluate b := by
  induction s with
  | refl => rfl
  | more _ step ih => exact ih.trans (evaluate_step step)

theorem checked_result {e : Expr} {t : Ty} (h : check e t = true) :
    ∃ v, evaluate e = some v ∧ Steps e v ∧ check v t = true ∧
      (Value v ∨ ∃ r, v = .trap r) := by
  obtain ⟨v, path, ht, terminal⟩ := terminates e t (check_sound h)
  refine ⟨v, ?_, path, (check_iff _ _).mpr ht, terminal⟩
  rw [evaluate_steps path]
  rcases terminal with val | ⟨r, rfl⟩
  · cases val <;> rfl
  · rfl

theorem checked_never_stuck {e : Expr} {t : Ty} (h : check e t = true) :
    evaluate e ≠ none := by
  obtain ⟨v, eq, _⟩ := checked_result h
  simp [eq]

/-- Close an integer expression under a fixed environment. Unary minus
    becomes subtraction from zero, including the minimum signed integer. -/
def embed (ρ : Integer.Env) : Integer.Expr → Expr
  | .lit n => .int n
  | .var i => .int (ρ i)
  | .neg a => .arith .sub (.int 0) (embed ρ a)
  | .bin op a b => .arith op (embed ρ a) (embed ρ b)

theorem embed_typed (ρ : Integer.Env) (a : Integer.Expr) :
    check (embed ρ a) .int = true := by
  induction a <;> simp_all [embed, check]

def outcome : Option Integer.Word → Expr
  | none => .trap .arithmetic
  | some n => .int n

theorem embed_correct (ρ : Integer.Env) (a : Integer.Expr) :
    evaluate (embed ρ a) = some (outcome (Integer.eval ρ a)) := by
  induction a with
  | lit | var => rfl
  | neg a ih =>
    simp only [embed, evaluate, ih, Integer.eval]
    cases Integer.eval ρ a <;> simp [outcome, compute, Integer.run]
  | bin op a b ha hb =>
    simp only [embed, evaluate, ha, hb, Integer.eval]
    cases Integer.eval ρ a <;> cases Integer.eval ρ b <;> simp [outcome, compute]
    split <;> simp_all

theorem fold_in_core (ρ : Integer.Env) (a : Integer.Expr) :
    evaluate (embed ρ (Integer.fold a)) = evaluate (embed ρ a) := by
  rw [embed_correct, embed_correct, Integer.fold_correct]

end Ixion.Core
