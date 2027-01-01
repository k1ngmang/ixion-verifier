import Ixion.Optimizer.Integer

namespace Ixion.CharRemainder

/-- JVM chars are UTF-16 code units, including isolated surrogates. -/
abbrev CodeUnit := BitVec 16

def promote (x : CodeUnit) : Integer.Word := x.setWidth 32

/-- A zero divisor raises ArithmeticException before the function returns. -/
def remainder (x y : CodeUnit) : Option CodeUnit :=
  if y = 0 then none else some (x % y)

private theorem promote_nat (x : CodeUnit) : (promote x).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

private theorem promote_nonnegative (x : CodeUnit) : (promote x).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, promote_nat]
  have := x.isLt
  omega

/-- IREM on the promoted operands already gives the promoted Char result.
    No truncation is needed, and both computations fail on the same inputs. -/
theorem irem_correct (x y : CodeUnit) :
    Integer.run .rem (promote x) (promote y) = (remainder x y).map promote := by
  have hz : promote y = 0 ↔ y = 0 := by
    rw [← BitVec.toNat_inj, promote_nat, ← BitVec.toNat_inj (x := y)]
    rfl
  simp only [Integer.run, remainder, hz]
  split
  · rfl
  simp only [Option.map_some, Option.some.injEq, BitVec.srem, promote_nonnegative]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.umod_eq, BitVec.toNat_umod, promote_nat]

end Ixion.CharRemainder
