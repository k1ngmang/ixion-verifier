import Std

namespace Ixion.Types

inductive Numeric where
  | char | int | float | double
  deriving DecidableEq, Repr

def rank : Numeric → Nat
  | .char => 0
  | .int => 1
  | .float => 2
  | .double => 3

-- Argument order follows TypeRelations.canWiden(expected, actual).
def canWiden (expected actual : Numeric) := decide (rank actual ≤ rank expected)

theorem widening_transitive {a b c : Numeric}
    (ab : canWiden b a = true) (bc : canWiden c b = true) :
    canWiden c a = true := by
  simp only [canWiden, decide_eq_true_eq] at *
  exact Nat.le_trans ab bc

/-- Alternatives are the distinct members of a normalized numeric union. -/
def target (alts : List Numeric) (src : Numeric) : Option Numeric :=
  if src ∈ alts then some src
  else match alts.filter (fun t => canWiden t src) with
    | [t] => some t
    | _ => none

theorem exact_wins {alts : List Numeric} {src : Numeric} (h : src ∈ alts) :
    target alts src = some src := by
  simp [target, h]

theorem unique_conversion {alts : List Numeric} {src dst : Numeric}
    (absent : src ∉ alts) :
    target alts src = some dst ↔
      alts.filter (fun t => canWiden t src) = [dst] := by
  simp only [target, ite_eq_right absent]
  cases alts.filter (fun t => canWiden t src) with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem target_sound {alts : List Numeric} {src dst : Numeric}
    (h : target alts src = some dst) : dst ∈ alts ∧ canWiden dst src = true := by
  by_cases present : src ∈ alts
  · rw [exact_wins present] at h
    cases h
    exact ⟨present, by simp [canWiden]⟩
  · apply List.mem_filter.mp
    rw [(unique_conversion present).mp h]
    simp

theorem ambiguous_direct :
    canWiden .float .int = true ∧
    target [.float, .double] .float = some .float ∧
    target [.float, .double] .int = none := by decide

end Ixion.Types
