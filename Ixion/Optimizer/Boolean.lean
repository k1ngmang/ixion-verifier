import Std

namespace Ixion.Boolean

inductive Op where
  | conj | disj | xor | eq | ne
  deriving Repr, DecidableEq

def Op.run : Op → Bool → Bool → Bool
  | .conj, a, b => a && b
  | .disj, a, b => a || b
  | .xor, a, b => a ^^ b
  | .eq, a, b => a == b
  | .ne, a, b => a != b

inductive Expr where
  | lit (b : Bool)
  | var (i : Nat)
  | neg (e : Expr)
  | bin (op : Op) (a b : Expr)
  deriving Repr, DecidableEq

abbrev Env := Nat → Bool

def eval (ρ : Env) : Expr → Bool
  | .lit b => b
  | .var i => ρ i
  | .neg e => !(eval ρ e)
  | .bin op a b => op.run (eval ρ a) (eval ρ b)

def nodes : Expr → Nat
  | .lit _ | .var _ => 1
  | .neg e => nodes e + 1
  | .bin _ a b => nodes a + nodes b + 1

-- Sorted variable indices model the set bits of a Kotlin monomial mask.
abbrev Mono := List Nat
abbrev Poly := List Mono

def factor (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: js => if i < j then i :: j :: js
               else if i = j then j :: js else j :: factor i js

def term (ρ : Env) : Mono → Bool
  | [] => true
  | i :: is => ρ i && term ρ is

theorem factor_correct (ρ : Env) (i : Nat) (m : Mono) :
    term ρ (factor i m) = (ρ i && term ρ m) := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    simp only [factor]
    split
    · rfl
    · split
      · subst j
        simp [term]
      · simp only [term, ih]
        rw [Bool.and_left_comm]

def product (m n : Mono) := m.foldr factor n

theorem product_correct (ρ : Env) (m n : Mono) :
    term ρ (product m n) = (term ρ m && term ρ n) := by
  unfold product
  induction m with
  | nil => simp [term]
  | cons i is ih => simp [factor_correct, term, ih, Bool.and_assoc]

def value (ρ : Env) : Poly → Bool
  | [] => false
  | m :: p => term ρ m ^^ value ρ p

def toggle (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p => if m = n then p else n :: toggle m p

theorem toggle_correct (ρ : Env) (m : Mono) (p : Poly) :
    value ρ (toggle m p) = (term ρ m ^^ value ρ p) := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    simp only [toggle]
    split
    · subst n
      simp only [value]
      cases term ρ m <;> cases value ρ p <;> rfl
    · simp only [value, ih]
      cases term ρ m <;> cases term ρ n <;> cases value ρ p <;> rfl

def add (p q : Poly) := q.foldr toggle p

theorem add_correct (ρ : Env) (p q : Poly) :
    value ρ (add p q) = (value ρ p ^^ value ρ q) := by
  unfold add
  induction q with
  | nil => simp [value]
  | cons m q ih =>
    simp only [List.foldr_cons, toggle_correct, ih, value]
    cases term ρ m <;> cases value ρ p <;> cases value ρ q <;> rfl

def mul : Poly → Poly → Poly
  | [], _ => []
  | m :: p, q => add (q.map (product m)) (mul p q)

theorem scale_correct (ρ : Env) (m : Mono) (q : Poly) :
    value ρ (q.map (product m)) = (term ρ m && value ρ q) := by
  induction q with
  | nil => simp [value]
  | cons n q ih =>
    simp only [List.map_cons, value, product_correct, ih]
    cases term ρ m <;> cases term ρ n <;> cases value ρ q <;> rfl

theorem mul_correct (ρ : Env) (p q : Poly) :
    value ρ (mul p q) = (value ρ p && value ρ q) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [mul, add_correct, scale_correct, ih, value]
    cases term ρ m <;> cases value ρ p <;> cases value ρ q <;> rfl

def combine : Op → Poly → Poly → Poly
  | .conj, p, q => mul p q
  | .disj, p, q => add (add p q) (mul p q)
  | .eq, p, q => toggle [] (add p q)
  | .xor, p, q | .ne, p, q => add p q

theorem combine_correct (ρ : Env) (op : Op) (p q : Poly) :
    value ρ (combine op p q) = op.run (value ρ p) (value ρ q) := by
  cases op <;> simp only [combine, add_correct, mul_correct, toggle_correct, term] <;>
    cases value ρ p <;> cases value ρ q <;> rfl

def normalize : Expr → Poly
  | .lit true => [[]]
  | .lit false => []
  | .var i => [[i]]
  | .neg e => toggle [] (normalize e)
  | .bin op a b => combine op (normalize a) (normalize b)

theorem normalize_correct (ρ : Env) (e : Expr) :
    value ρ (normalize e) = eval ρ e := by
  induction e with
  | lit b => cases b <;> rfl
  | var i => simp [normalize, value, term, eval]
  | neg e ih => simp [normalize, toggle_correct, term, ih, eval]
  | bin op a b ha hb => simp [normalize, combine_correct, ha, hb, eval]

def emitMono : Mono → Expr
  | [] => .lit true
  | [i] => .var i
  | i :: j :: js => .bin .conj (.var i) (emitMono (j :: js))

def emit : Poly → Expr
  | [] => .lit false
  | [m] => emitMono m
  | m :: n :: p => .bin .xor (emitMono m) (emit (n :: p))

theorem emitMono_correct (ρ : Env) (m : Mono) :
    eval ρ (emitMono m) = term ρ m := by
  induction m with
  | nil => rfl
  | cons i is ih =>
    cases is with
    | nil => simp [emitMono, eval, term]
    | cons j js => simp only [emitMono, eval, Op.run, ih, term]

theorem emit_correct (ρ : Env) (p : Poly) :
    eval ρ (emit p) = value ρ p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    cases p with
    | nil => simp [emit, emitMono_correct, value]
    | cons n q => simp only [emit, eval, Op.run, emitMono_correct, ih, value]

def candidate (p : Poly) : Expr :=
  let direct := emit p
  let inverse := Expr.neg (emit (toggle [] p))
  if nodes direct ≤ nodes inverse then direct else inverse

theorem candidate_correct (ρ : Env) (p : Poly) :
    eval ρ (candidate p) = value ρ p := by
  unfold candidate
  dsimp only
  split <;> simp [eval, emit_correct, toggle_correct, term]

-- A budget refusal can always leave the input unchanged.
def optimize (e : Expr) : Expr :=
  let out := candidate (normalize e)
  if nodes out < nodes e then out else e

theorem optimize_correct (ρ : Env) (e : Expr) :
    eval ρ (optimize e) = eval ρ e := by
  unfold optimize
  dsimp only
  split <;> simp [candidate_correct, normalize_correct]

theorem optimize_size (e : Expr) : nodes (optimize e) ≤ nodes e := by
  unfold optimize
  dsimp only
  split <;> omega

end Ixion.Boolean

namespace Ixion.Boolean

/-- A local pass may decline a rewrite, e.g. when a resource limit is hit. -/
def visit (allow : Expr → Bool) (e : Expr) :=
  if allow e then optimize e else e

def rewrite (allow : Expr → Bool) : Expr → Expr
  | .lit b => .lit b
  | .var i => .var i
  | .neg e => visit allow (.neg (rewrite allow e))
  | .bin op a b => visit allow (.bin op (rewrite allow a) (rewrite allow b))

theorem visit_correct (allow : Expr → Bool) (ρ : Env) (e : Expr) :
    eval ρ (visit allow e) = eval ρ e := by
  unfold visit
  split <;> simp [optimize_correct]

theorem visit_size (allow : Expr → Bool) (e : Expr) :
    nodes (visit allow e) ≤ nodes e := by
  unfold visit
  split
  · exact optimize_size e
  · exact Nat.le_refl _

theorem rewrite_correct (allow : Expr → Bool) (ρ : Env) (e : Expr) :
    eval ρ (rewrite allow e) = eval ρ e := by
  induction e <;> simp_all only [rewrite, visit_correct, eval]

theorem rewrite_size (allow : Expr → Bool) (e : Expr) :
    nodes (rewrite allow e) ≤ nodes e := by
  induction e with
  | lit | var => exact Nat.le_refl _
  | neg e ih =>
    apply Nat.le_trans (visit_size allow (.neg (rewrite allow e)))
    exact Nat.add_le_add_right ih _
  | bin op a b ha hb =>
    apply Nat.le_trans (visit_size allow (.bin op (rewrite allow a) (rewrite allow b)))
    exact Nat.add_le_add_right (Nat.add_le_add ha hb) _

end Ixion.Boolean
