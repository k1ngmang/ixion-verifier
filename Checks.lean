import Ixion

namespace IntegerChecks
open Ixion.Integer

example : run .div (BitVec.ofInt 32 (-7)) 3 = some (BitVec.ofInt 32 (-2)) := by decide
example : run .rem (BitVec.ofInt 32 (-7)) 3 = some (BitVec.ofInt 32 (-1)) := by decide
example : run .div 0x80000000 0xffffffff = some 0x80000000 := by decide
example : eval (fun _ => 0) (fold (.bin .mul (.lit 0) (.bin .div (.lit 7) (.lit 0)))) =
    none := by decide

#print axioms fold_correct
#print axioms fold_size
end IntegerChecks

open Ixion.Boolean

private def a := Expr.var 0
private def b := Expr.var 1

example : optimize (.bin .xor (.bin .xor a b) a) = b := by decide
example : optimize (.bin .disj a (.neg a)) = .lit true := by decide
example : optimize (.bin .conj a a) = a := by decide
example : optimize (.bin .eq a a) = .lit true := by decide
example : optimize (.bin .ne a a) = .lit false := by decide
example : optimize (.bin .xor (.lit true) a) = .neg a := by decide
example : optimize (.bin .disj a b) = .bin .disj a b := by decide
example : rewrite (fun e => nodes e ≤ 3) (.bin .disj (.bin .xor a a) b) = b := by decide

namespace CoverageChecks
open Ixion.Matching

example : useful [[some true, none], [some false, none]] [none, none] = false := by decide
example : useful [[some true, none], [none, some true]] [none, none] = true := by decide
example : useful [[none, some false]] [some true, some false] = false := by decide
example : useful (unconditional [⟨[none], true⟩]) [none] = true := by decide
example : useful [] [] = true := by decide
example : useful [[]] [] = false := by decide

#print axioms useful_correct
#print axioms checked_case
open Ixion.Matching.Lists
example : exhaustive [⟨[], false⟩, ⟨[none], true⟩] = true := by decide
example : exhaustive [⟨[], false⟩, ⟨[none], false⟩] = false := by decide
example : exhaustive [⟨[], false⟩, ⟨[some true], true⟩, ⟨[some false], true⟩] = true := by decide
#print axioms exhaustive_correct
#print axioms safe_element
end CoverageChecks

#print axioms rewrite_correct
#print axioms rewrite_size
#print axioms Ixion.Types.target_sound

open Ixion.Types.Union

#print axioms normalized_composition
#print axioms exact_after_substitution
#print axioms Ambiguity.widening_not_stable

example : normalize (substitute (fun _ => .never) (.union (.atom 0) (.atom 1))) =
    .finite [] := by decide
example : normalize (substitute (fun _ => .any) (.union (.atom 0) .never)) =
    .top := by decide

-- Normalization keeps distinct numeric alternatives even when widening is possible.
example : normalize (.union (.atom 1) (.union .never (.union (.atom 0) (.atom 1)))) =
    .finite [0, 1] := by decide
example : (normalize (ofList [])).toTy = .never := by decide
example : (normalize (ofList [.never, .atom 2, .atom 2])).toTy = .atom 2 := by decide
example : normalize (ofList [.atom 0, .union .any .never, .atom 1]) = .top := by decide

#print axioms normalize_eq_iff
#print axioms idempotent
#print axioms union_source

-- An exact member wins. Two widening targets without an exact match are ambiguous.
private def numericWiden (dst src : Nat) : Bool := decide (src ≤ dst)

example : assignable numericWiden (.finite [1, 2]) (.finite [0]) = false := by decide
example : assignable numericWiden (.finite [1, 2]) (.finite [1]) = true := by decide
example : assignable numericWiden (.finite [1, 2]) (.finite [0, 1]) = false := by decide
example : assignable numericWiden .top (.finite []) = true := by decide
example : assignable numericWiden (.finite []) .top = false := by decide

namespace StructuralChecks
open Ixion.Types.Structural

private def box : Decl := ⟨"demo", "Box", .struct⟩
private def integer := Ty.num .int
private def real := Ty.num .float

example : assignable real integer = true := by decide
example : assignable (.list real) (.list integer) = false := by decide
example : assignable (.list .any) (.list .never) = false := by decide
example : assignable (.applied box (.cons real .nil))
    (.applied box (.cons integer .nil)) = false := by decide
example : assignable (.fn .nil real) (.fn .nil integer) = false := by decide
example : assignable .any (.tuple integer (.cons (.list .unknown) .nil)) = false := by decide
example : assignable (.param ⟨box, 0⟩)
    (.param ⟨{box with moduleName := "other"}, 0⟩) = false := by decide

#print axioms applied_invariant
#print axioms function_invariant
end StructuralChecks

namespace SubstitutionChecks
open Ixion.Types.Structural

private def p : Param := ⟨⟨"demo", "Pair", .adt⟩, 0⟩
private def q : Param := ⟨p.owner, 1⟩
private def chain (k : Param) : Ixion.Types.Structural.Ty :=
  if k = p then .param q else if k = q then .num .int else .param k

example : subst chain (.param p) = .param q := by decide
example : subst (compose chain chain) (.param p) = .num .int := by decide
example : subst (replace p (.list (.param p))) (.param p) = .list (.param p) := by decide
example : subst chain (.fn (.cons (.list (.param p)) .nil) (.param q)) =
    .fn (.cons (.list (.param q)) .nil) (.num .int) := by decide

#print axioms subst_compose
#print axioms subst_assignable
end SubstitutionChecks

namespace CommonChecks
open Ixion.Types.Common

example : common [] = .finite [] := by decide
example : common [.finite [], .finite [0], .finite [3]] = .finite [3] := by decide
example : common [.finite [1, 2], .finite [3]] = .finite [1, 2, 3] := by decide
example : common [.finite [1], .top] = .top := by decide
#print axioms common_accepts
#print axioms permutation_invariant
#print axioms pairwise_loses_alternative
end CommonChecks

namespace RemappingChecks
open Ixion.Types.Remapping

example : target [2, 3] 1 = none := by decide
example : target [1, 2, 3] 1 = some 1 := by decide
example : mapping [2, 4] [0, 1, 4] = [(0, 2), (1, 2)] := by decide
example : convert (mapping [2, 4] [0, 1, 4]) 4 = 4 := by decide
#print axioms runtime_safe
#print axioms convert_target
end RemappingChecks
