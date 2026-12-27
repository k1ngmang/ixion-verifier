import Ixion.Types.Union

namespace Ixion.Types.Union

/-- Widening is supplied by the caller, with expected type first.
    An exact match wins even if other alternatives could accept the value. -/
def accepts (widen : Nat → Nat → Bool) (expected : List Nat) (src : Nat) : Bool :=
  expected.contains src || (expected.filter (fun dst => widen dst src)).length == 1

/-- Mirrors TypeRelations.isAssignable after resolution. Unknown types and JVM
    reflection are outside this relation. A source union must fit branch by branch. -/
def assignable (widen : Nat → Nat → Bool) : Form → Form → Bool
  | .top, _ => true
  | .finite _, .top => false
  | .finite dst, .finite src => src.all (accepts widen dst)

variable (widen : Nat → Nat → Bool)

theorem from_never (dst : Form) : assignable widen dst (.finite []) = true := by
  cases dst <;> rfl

theorem to_never (src : Form) :
    assignable widen (.finite []) src = true ↔ src = .finite [] := by
  cases src with
  | top => simp [assignable]
  | finite xs => cases xs <;> simp [assignable, accepts]

theorem to_any (src : Form) : assignable widen .top src = true := by rfl

theorem from_any (dst : Form) :
    assignable widen dst .top = true ↔ dst = .top := by
  cases dst <;> simp [assignable]

theorem exact_subset {src dst : List Nat} (h : src ⊆ dst) :
    assignable widen (.finite dst) (.finite src) = true := by
  rw [assignable, List.all_eq_true]
  intro i hi
  simp [accepts, h hi]

theorem reflexive (t : Form) : assignable widen t t = true := by
  cases t with
  | top => rfl
  | finite xs => exact exact_subset widen (fun _ h => h)

theorem union_source (dst : Form) (a b : Ty) :
    assignable widen dst (normalize (.union a b)) =
      (assignable widen dst (normalize a) && assignable widen dst (normalize b)) := by
  cases dst with
  | top => rfl
  | finite xs =>
    have fits (t : Ty) : assignable widen (.finite xs) (normalize t) = true ↔
        ¬ denotes none t ∧ ∀ i, denotes (some i) t → accepts widen xs i = true := by
      simp only [← normalize_correct]
      cases normalize t <;> simp [assignable, Form.contains, List.all_eq_true]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, fits, fits, fits]
    simp only [denotes]
    grind

end Ixion.Types.Union
