import Ixion.Types.Assignability
import Ixion.Types.Widening

namespace Ixion.Types.Union

/-- Map each opaque leaf to its replacement. Ground leaves map to themselves.
    This describes simultaneous substitution at a union boundary. -/
def substitute (σ : Nat → Ty) : Ty → Ty
  | .never => .never
  | .any => .any
  | .atom i => σ i
  | .union a b => .union (substitute σ a) (substitute σ b)

theorem denotes_substitute (σ : Nat → Ty) (x : Option Nat) (t : Ty) :
    denotes x (substitute σ t) ↔
      denotes none t ∨ ∃ i, denotes (some i) t ∧ denotes x (σ i) := by
  induction t with
  | union a b ha hb =>
    simp only [substitute, denotes, ha, hb]
    grind
  | _ => simp [substitute, denotes]

theorem substitute_congr (σ : Nat → Ty) {a b : Ty} (h : normalize a = normalize b) :
    normalize (substitute σ a) = normalize (substitute σ b) := by
  have eq := (normalize_eq_iff _ _).mp h
  apply (normalize_eq_iff _ _).mpr
  intro x
  simp only [denotes_substitute, eq]

/-- The compiler can store a normalized set before the replacements are known. -/
theorem normalize_before_substitution (σ : Nat → Ty) (t : Ty) :
    normalize (substitute σ (normalize t).toTy) = normalize (substitute σ t) :=
  substitute_congr σ (idempotent t)

theorem compose_substitution (τ σ : Nat → Ty) (t : Ty) :
    substitute τ (substitute σ t) = substitute (fun i => substitute τ (σ i)) t := by
  induction t <;> simp_all [substitute]

theorem normalized_composition (τ σ : Nat → Ty) (t : Ty) :
    normalize (substitute τ (normalize (substitute σ t)).toTy) =
      normalize (substitute (fun i => substitute τ (σ i)) t) := by
  rw [normalize_before_substitution, compose_substitution]

/-- Membership of an exact alternative survives even a replacement by a union. -/
theorem exact_after_substitution (widen : Nat → Nat → Bool)
    (σ : Nat → Ty) (t : Ty) (i : Nat) (h : denotes (some i) t) :
    assignable widen (normalize (substitute σ t)) (normalize (σ i)) = true := by
  have subset (x : Option Nat) : Form.contains x (normalize (σ i)) →
      Form.contains x (normalize (substitute σ t)) := by
    rw [normalize_correct, normalize_correct, denotes_substitute]
    exact fun hx => Or.inr ⟨i, h, hx⟩
  cases hd : normalize (substitute σ t) with
  | top => rfl
  | finite dst =>
    cases hs : normalize (σ i) with
    | top =>
      specialize subset none
      simp [hs, hd, Form.contains] at subset
    | finite src =>
      apply exact_subset
      intro j hj
      specialize subset (some j)
      simp [hs, hd, Form.contains] at subset
      exact subset hj

namespace Ambiguity

-- 0 = int, 1 = float, 2 = double, 4 = parameter T.
def numeric : Nat → Option Numeric
  | 0 => some .int
  | 1 => some .float
  | 2 => some .double
  | _ => none

def widen (dst src : Nat) : Bool :=
  match numeric dst, numeric src with
  | some d, some s => canWiden d s
  | _, _ => false

def bindDouble (i : Nat) : Ty := if i = 4 then .atom 2 else .atom i
def expected := Ty.union (.atom 4) (.atom 1)

/-- int fits T | float by widening to float. After T := double both
    conversions compete. This concerns TypeRelations, not program acceptance. -/
theorem widening_not_stable :
    assignable widen (normalize expected) (.finite [0]) = true ∧
    assignable widen (normalize (substitute bindDouble expected)) (.finite [0]) = false := by
  decide

end Ambiguity
end Ixion.Types.Union
