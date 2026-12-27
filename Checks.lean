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

#print axioms rewrite_correct
#print axioms rewrite_size
#print axioms Ixion.Types.target_sound
