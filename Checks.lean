import Ixion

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
example : Variants.exhaustive [⟨0, 0, false⟩, ⟨1, 1, true⟩] [.arm 0 []] = true := by decide
example : Variants.exhaustive [⟨0, 0, false⟩, ⟨1, 1, false⟩] [.arm 0 []] = false := by decide
example : Variants.exhaustive [⟨0, 0, false⟩, ⟨1, 1, false⟩]
    [.arm 0 [], .arm 1 [some true], .arm 1 [some false]] = true := by decide
#print axioms Variants.exhaustive_iff_all
#print axioms Variants.drop_uninhabited
open Ixion.Matching.Inhabitation
private def cycleOnly : Graph := fun _ => [[0]]
private def withBase : Graph := fun i => if i = 0 then [[1]] else [[0], []]
example : ¬ InhabitedAt cycleOnly 0 := safe_to_omit cycleOnly 2 0 (by decide)
example : InhabitedAt withBase 0 := ⟨2, by decide⟩
example : search cycleOnly true 1 [] 0 = true := by decide
example : search withBase false 2 [] 0 = true := by decide
#print axioms safe_to_omit
#print axioms lower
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
