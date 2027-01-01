import Std

namespace Ixion.Flow

/-- Blocks are right-associated sequences. Missing else arms become skip.
    Conditions are nondeterministic. Each loop may execute zero times. -/
inductive Stmt where
  | skip
  | expr (isNever : Bool)
  | ret
  | seq (a b : Stmt)
  | branch (yes no : Stmt)
  | loop (body : Stmt)
  deriving Repr, DecidableEq

def block (xs : List Stmt) := xs.foldr Stmt.seq Stmt.skip

def exits : Stmt → Bool
  | .skip | .loop _ => false
  | .expr n => n
  | .ret => true
  | .seq a b => exits a || exits b
  | .branch yes no => exits yes && exits no

inductive Outcome where
  | next | returned | aborted
  deriving DecidableEq, Repr

/-- Finite executions. A never expression may abort or diverge, but cannot
    produce a normal value. Divergence has no derivation. -/
inductive Runs : Stmt → Outcome → Prop where
  | skip : Runs .skip .next
  | normal : Runs (.expr false) .next
  | abort (n) : Runs (.expr n) .aborted
  | ret : Runs .ret .returned
  | thenRun : Runs a .next → Runs b out → Runs (.seq a b) out
  | stop : Runs a out → out ≠ .next → Runs (.seq a b) out
  | yes : Runs a out → Runs (.branch a b) out
  | no : Runs b out → Runs (.branch a b) out
  | done : Runs (.loop body) .next
  | repeatLoop : Runs body .next → Runs (.loop body) out → Runs (.loop body) out
  | breakOut : Runs body out → out ≠ .next → Runs (.loop body) out

theorem block_exits (xs : List Stmt) : exits (block xs) = xs.any exits := by
  unfold block
  induction xs <;> simp_all [exits]

theorem fallthrough {s : Stmt} (h : Runs s .next) : exits s = false := by
  induction s with
  | seq a b ha hb =>
    cases h with
    | thenRun left right => simp [exits, ha left, hb right]
    | stop _ ne => exact False.elim (ne rfl)
  | branch a b ha hb =>
    cases h with
    | yes left => simp [exits, ha left]
    | no right => simp [exits, hb right]
  | expr n => cases h; rfl
  | ret => cases h
  | _ => rfl

theorem exits_sound {s : Stmt} (h : exits s = true) {out : Outcome} (run : Runs s out) :
    out = .returned ∨ out = .aborted := by
  cases out with
  | next => simp [fallthrough run] at h
  | returned => exact Or.inl rfl
  | aborted => exact Or.inr rfl

/-- Completeness is relative to this control-flow abstraction. A concrete
    condition may be constant or correlated with an earlier branch. -/
theorem may_continue (s : Stmt) : exits s = false ↔ Runs s .next := by
  refine ⟨?_, fallthrough⟩
  induction s with
  | skip => exact fun _ => .skip
  | expr n =>
    cases n
    · exact fun _ => .normal
    · simp [exits]
  | ret => simp [exits]
  | loop => exact fun _ => .done
  | seq a b ha hb =>
    simp only [exits, Bool.or_eq_false_iff]
    exact fun h => .thenRun (ha h.1) (hb h.2)
  | branch a b ha hb =>
    intro h
    cases hx : exits a with
    | false => exact .yes (ha hx)
    | true => exact .no (hb (by simpa [exits, hx] using h))

theorem block_sound (xs : List Stmt) (h : xs.any exits = true) :
    ¬ Runs (block xs) .next := by
  intro run
  rw [← block_exits, fallthrough run] at h
  contradiction

end Ixion.Flow
