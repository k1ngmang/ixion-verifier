import Ixion.Types.Widening

namespace Ixion.Types.Structural

inductive Kind where
  | struct | adt | function
  deriving DecidableEq, Repr

structure Decl where
  moduleName : String
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- The display name is deliberately absent from TypeParameter.equals. -/
structure Param where
  owner : Decl
  index : Nat
  deriving DecidableEq, Repr

/- The non-union fragment of types.Type. Opaque names identify distinct
    non-numeric primitives and external types after name resolution. -/
mutual
  inductive Ty where
    | never | any | unknown
    | num (n : Numeric)
    | opaqueType (name : String)
    | param (p : Param)
    | list (element : Ty)
    | tuple (first : Ty) (rest : Args)
    | fn (params : Args) (result : Ty)
    | applied (decl : Decl) (args : Args)
    deriving DecidableEq, Repr
  inductive Args where
    | nil
    | cons (head : Ty) (tail : Args)
    deriving DecidableEq, Repr
end

mutual
  def resolved : Ty → Bool
    | .unknown => false
    | .list t => resolved t
    | .tuple t ts => resolved t && allResolved ts
    | .fn ts t => allResolved ts && resolved t
    | .applied _ ts => allResolved ts
    | _ => true
  def allResolved : Args → Bool
    | .nil => true
    | .cons t ts => resolved t && allResolved ts
end

def widens : Ty → Ty → Bool
  | .num dst, .num src => canWiden dst src
  | _, _ => false

/-- Direction follows TypeRelations.isAssignable(expected, actual).
    Resolution is checked even before identity, never and any. -/
def assignable (dst src : Ty) : Bool :=
  resolved dst && resolved src &&
    (decide (src = .never) || decide (dst = src) || decide (dst = .any) || widens dst src)

theorem resolved_both {dst src : Ty} (h : assignable dst src = true) :
    resolved dst = true ∧ resolved src = true := by
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem self (t : Ty) : assignable t t = resolved t := by
  simp [assignable]

theorem from_never (t : Ty) : assignable t .never = resolved t := by
  simp [assignable, resolved]

theorem to_any (t : Ty) : assignable .any t = resolved t := by
  simp [assignable, resolved]

theorem list_invariant (a b : Ty) :
    assignable (.list a) (.list b) = true ↔ resolved a = true ∧ a = b := by
  simp [assignable, resolved, widens]
  grind

theorem tuple_invariant (a b : Ty) (xs ys : Args) :
    assignable (.tuple a xs) (.tuple b ys) = true ↔
      resolved a = true ∧ allResolved xs = true ∧ a = b ∧ xs = ys := by
  simp [assignable, resolved, widens]
  grind

theorem function_invariant (xs ys : Args) (r s : Ty) :
    assignable (.fn xs r) (.fn ys s) = true ↔
      allResolved xs = true ∧ resolved r = true ∧ xs = ys ∧ r = s := by
  simp [assignable, resolved, widens]
  grind

theorem applied_invariant (d e : Decl) (xs ys : Args) :
    assignable (.applied d xs) (.applied e ys) = true ↔
      allResolved xs = true ∧ d = e ∧ xs = ys := by
  simp [assignable, resolved, widens]
  grind

theorem parameter_identity (p q : Param) :
    assignable (.param p) (.param q) = true ↔ p.owner = q.owner ∧ p.index = q.index := by
  cases p
  cases q
  simp [assignable, resolved, widens]

end Ixion.Types.Structural
