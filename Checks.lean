import Ixion

namespace CoreChecks
open Ixion.Core

example : HasType (andThen (.bool false) (.trap .panic)) .bool :=
  .select .bool .trap .bool
example : Step (andThen (.bool false) (.trap .panic)) (.bool false) := short_and _
example : Step (.arith .add (.trap .panic) (.trap .arithmetic)) (.trap .panic) := .failLeft
example : Step (.arith .div (.int 1) (.int 0)) (.trap .arithmetic) := .computeInt
example : ¬ HasType (.arith .add (.bool true) (.int 0)) .int := by
  intro h
  cases h with
  | arith left _ => cases left

#print axioms safety
#print axioms deterministic
#print axioms terminates
example : check (.arith .add (.bool true) (.int 1)) .int = false := by decide
example : evaluate (.arith .add (.bool true) (.int 1)) = none := by decide
example : evaluate (andThen (.bool false) (.trap .panic)) = some (.bool false) := by decide
example : evaluate (.arith .div (.int 1) (.int 0)) = some (.trap .arithmetic) := by decide
example : evaluate (.arith .add (.trap .panic) (.arith .div (.int 1) (.int 0))) =
    some (.trap .panic) := by decide
#print axioms check_iff
#print axioms checked_result
#print axioms fold_in_core
example : evaluate (orElseBool (.bool true) (.trap .panic)) = some (.bool true) := by decide
example : evaluate (binaryBool .xor (.bool true) (.trap .panic)) = some (.trap .panic) := by decide
#print axioms rewrite_context
#print axioms fold_context
#print axioms unsafe_cancellation
end CoreChecks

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
