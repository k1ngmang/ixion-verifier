import Ixion

open Ixion.Boolean

namespace FlowChecks
open Ixion.Flow

example : exits (.branch .ret (.expr true)) = true := by decide
example : exits (.branch .ret .skip) = false := by decide
example : exits (.loop .ret) = false := by decide
example : exits (block [.expr false, .ret, .skip]) = true := by decide
#print axioms exits_sound
#print axioms may_continue
end FlowChecks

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
end CoverageChecks

#print axioms rewrite_correct
#print axioms rewrite_size
#print axioms Ixion.Types.target_sound

open Ixion.Types.Union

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
