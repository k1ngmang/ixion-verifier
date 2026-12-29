import Ixion.Matching.Boolean

namespace Ixion.Matching.Lists

/-- A list of Boolean fields with an optional trailing rest binding or wildcard. -/
structure Pat where
  fields : Row
  rest : Bool

/-- The nil/cons view used for coverage, with a wildcard for a rest pattern. -/
inductive Cover where
  | nil | wild
  | cons (head : Option Bool) (tail : Cover)

def compile (p : Pat) : Cover :=
  p.fields.foldr Cover.cons (if p.rest then .wild else .nil)

def test : Cover → Values → Prop
  | .nil, xs => xs = []
  | .wild, _ => True
  | .cons _ _, [] => False
  | .cons h t, x :: xs => accepts h x = true ∧ test t xs

/-- Runtime length guard and prefix test. -/
def Fits (p : Pat) (v : Values) : Prop :=
  (if p.rest then p.fields.length ≤ v.length else p.fields.length = v.length) ∧
    Matches p.fields (v.take p.fields.length)

theorem compile_correct (p : Pat) (v : Values) : test (compile p) v ↔ Fits p v := by
  rcases p with ⟨ps, rest⟩
  unfold compile Fits
  induction ps generalizing v with
  | nil => cases rest <;> cases v <;> simp [test, Matches]
  | cons h t ih =>
    cases v with
    | nil => cases rest <;> simp [test, Matches]
    | cons x xs =>
      cases rest <;> simp at ih <;> simp [test, Matches, ih, and_left_comm]

theorem safe_element {p : Pat} {v : Values} (h : test (compile p) v)
    {i : Nat} (hi : i < p.fields.length) : i < v.length := by
  have len := ((compile_correct p v).mp h).1
  split at len <;> omega

theorem rest_length {p : Pat} {v : Values} (h : test (compile p) v) :
    p.fields.length + (v.drop p.fields.length).length = v.length := by
  have len := ((compile_correct p v).mp h).1
  rw [List.length_drop]
  split at len <;> omega

/-- One position beyond the longest prefix distinguishes exact lengths from
    open tails. Truncation there preserves every individual decision. -/
theorem truncate (p : Pat) (v : Values) {n : Nat} (hn : p.fields.length < n) :
    Fits p (v.take n) ↔ Fits p v := by
  unfold Fits
  rw [List.length_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hn)]
  split <;> simp [Nat.min_def] <;> split <;> grind

def bound : List Pat → Nat
  | [] => 0
  | p :: ps => max (p.fields.length + 1) (bound ps)

theorem below_bound {ps : List Pat} {p : Pat} (h : p ∈ ps) :
    p.fields.length < bound ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [bound]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

def Missing (ps : List Pat) (v : Values) := ∀ p ∈ ps, ¬ Fits p v

theorem bounded_witness (ps : List Pat) :
    (∃ v, Missing ps v) ↔ ∃ v, v.length ≤ bound ps ∧ Missing ps v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.take (bound ps), by simp [Nat.min_le_left], ?_⟩
    intro p hp h
    exact hv p hp ((truncate p v (below_bound hp)).mp h)
  · rintro ⟨v, _, hv⟩
    exact ⟨v, hv⟩

/-- Small executable oracle for exhaustive tests. Cost is exponential in
    the maximum prefix length, independent of runtime input lengths. -/
def vectors : Nat → List Values
  | 0 => [[]]
  | n + 1 => [] :: ((vectors n).map (true :: ·) ++ (vectors n).map (false :: ·))

theorem mem_vectors (n : Nat) (v : Values) : v ∈ vectors n ↔ v.length ≤ n := by
  induction n generalizing v with
  | zero => cases v <;> simp [vectors]
  | succ n ih =>
    cases v with
    | nil => simp [vectors]
    | cons b bs => cases b <;> simp [vectors, ih]

def matchesList (p : Pat) (v : Values) : Bool :=
  (if p.rest then decide (p.fields.length ≤ v.length) else decide (p.fields.length = v.length)) &&
    decideMatches p.fields (v.take p.fields.length)

theorem matchesList_correct (p : Pat) (v : Values) :
    matchesList p v = true ↔ Fits p v := by
  cases h : p.rest <;> simp [matchesList, Fits, matches_correct, h]

def exhaustive (ps : List Pat) : Bool :=
  (vectors (bound ps)).all (fun v => ps.any (fun p => matchesList p v))

theorem exhaustive_correct (ps : List Pat) :
    exhaustive ps = true ↔ ∀ v, ∃ p ∈ ps, test (compile p) v := by
  have h := not_congr (bounded_witness ps)
  simp [Missing] at h
  simp only [exhaustive, List.all_eq_true, List.any_eq_true, matchesList_correct,
    mem_vectors, compile_correct]
  exact h.symm

end Ixion.Matching.Lists
