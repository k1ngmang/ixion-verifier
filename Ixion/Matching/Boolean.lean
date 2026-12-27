import Std

namespace Ixion.Matching

/-- none is a wildcard. Columns describe Boolean fields after product expansion. -/
abbrev Row := List (Option Bool)
abbrev Matrix := List Row
abbrev Values := List Bool

def accepts : Option Bool → Bool → Bool
  | none, _ => true
  | some a, b => a == b

def Matches : Row → Values → Prop
  | [], [] => True
  | p :: ps, b :: bs => accepts p b = true ∧ Matches ps bs
  | _, _ => False

def Covered (rows : Matrix) (v : Values) := ∃ r ∈ rows, Matches r v

def specialize (b : Bool) : Matrix → Matrix
  | [] => []
  | [] :: rows => specialize b rows
  | (p :: ps) :: rows =>
    if accepts p b then ps :: specialize b rows else specialize b rows

theorem specialize_correct (b : Bool) (rows : Matrix) (bs : Values) :
    Covered (specialize b rows) bs ↔ Covered rows (b :: bs) := by
  induction rows with
  | nil => simp [specialize, Covered]
  | cons p rows ih =>
    unfold Covered at *
    cases p with
    | nil => simp [specialize, Matches, ih, or_and_right, exists_or]
    | cons p ps =>
      rw [specialize]
      split <;> simp_all [Matches, or_and_right, exists_or]

/-- Test whether a candidate adds a value outside the union of previous rows.
    The reference explores both Boolean constructors without a fuel cutoff. -/
def useful (rows : Matrix) : Row → Bool
  | [] => !(rows.contains [])
  | p :: ps =>
    (accepts p true && useful (specialize true rows) ps) ||
    (accepts p false && useful (specialize false rows) ps)

private theorem empty_covered (rows : Matrix) : Covered rows [] ↔ [] ∈ rows := by
  constructor
  · rintro ⟨r, hr, hm⟩
    cases r with
    | nil => exact hr
    | cons => simp [Matches] at hm
  · exact fun h => ⟨[], h, trivial⟩

theorem useful_correct (rows : Matrix) (q : Row) :
    useful rows q = true ↔ ∃ v, Matches q v ∧ ¬ Covered rows v := by
  induction q generalizing rows with
  | nil =>
    simp only [useful, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    constructor
    · exact fun h => ⟨[], trivial, mt (empty_covered _).mp h⟩
    · rintro ⟨v, hm, h⟩
      cases v with
      | nil => exact mt (empty_covered _).mpr h
      | cons => simp [Matches] at hm
  | cons p ps ih =>
    simp only [useful, Bool.or_eq_true, Bool.and_eq_true, ih, specialize_correct]
    constructor
    · rintro (⟨ha, bs, hm, h⟩ | ⟨ha, bs, hm, h⟩)
      · exact ⟨true :: bs, ⟨ha, hm⟩, h⟩
      · exact ⟨false :: bs, ⟨ha, hm⟩, h⟩
    · rintro ⟨v, hm, h⟩
      cases v with
      | nil => simp [Matches] at hm
      | cons b bs =>
        rw [Matches] at hm
        cases b
        · exact Or.inr ⟨hm.1, bs, hm.2, h⟩
        · exact Or.inl ⟨hm.1, bs, hm.2, h⟩

theorem redundant_iff (rows : Matrix) (q : Row) :
    useful rows q = false ↔ ∀ v, Matches q v → Covered rows v := by
  rw [← Bool.not_eq_true, useful_correct]
  simp

theorem wildcard (n : Nat) (v : Values) :
    Matches (List.replicate n none) v ↔ v.length = n := by
  induction n generalizing v <;> cases v <;>
    simp_all [List.replicate_succ, Matches, accepts]

theorem exhaustive_iff (rows : Matrix) (width : Nat) :
    useful rows (List.replicate width none) = false ↔
      ∀ v, v.length = width → Covered rows v := by
  simp only [redundant_iff, wildcard]

structure Branch where
  row : Row
  guarded : Bool

def unconditional (branches : List Branch) : Matrix :=
  (branches.filter (fun b => !b.guarded)).map Branch.row

def decideMatches : Row → Values → Bool
  | [], [] => true
  | p :: ps, b :: bs => accepts p b && decideMatches ps bs
  | _, _ => false

theorem matches_correct (r : Row) (v : Values) :
    decideMatches r v = true ↔ Matches r v := by
  induction r generalizing v <;> cases v <;> simp_all [decideMatches, Matches]

/-- Model guards that return normally. A guard can depend on the input.
    Earlier branches are considered first. -/
def selects (guard : Branch → Values → Bool) (v : Values) : List Branch → Option Branch
  | [] => none
  | b :: rest =>
    if (decideMatches b.row v && (!b.guarded || guard b v)) then some b
    else selects guard v rest

private theorem covered_cons (b : Branch) (rest : List Branch) (v : Values) :
    Covered (unconditional (b :: rest)) v ↔
      (b.guarded = false ∧ Matches b.row v) ∨ Covered (unconditional rest) v := by
  cases hg : b.guarded <;>
    simp [Covered, unconditional, hg, or_and_right, exists_or]

private theorem all_false (bs : List Branch) (v : Values) :
    selects (fun _ _ => false) v bs ≠ none → Covered (unconditional bs) v := by
  induction bs with
  | nil => simp [selects]
  | cons b rest ih =>
    rw [covered_cons, selects]
    split
    · rename_i h
      simp [matches_correct] at h
      exact fun _ => Or.inl ⟨h.2, h.1⟩
    · exact fun h => Or.inr (ih h)

theorem unconditional_iff (branches : List Branch) (v : Values) :
    Covered (unconditional branches) v ↔ ∀ guard, selects guard v branches ≠ none := by
  constructor
  · induction branches with
    | nil => simp [Covered, unconditional]
    | cons b rest ih =>
      rw [covered_cons]
      rintro (⟨hg, hm⟩ | hr) guard
      · simp [selects, hg, (matches_correct _ _).mpr hm]
      · rw [selects]
        split
        · simp
        · exact ih hr guard
  · exact fun h => all_false branches v (h _)

theorem checked_case (bs : List Branch) (n : Nat)
    (h : useful (unconditional bs) (List.replicate n none) = false)
    (v : Values) (hv : v.length = n) (guard : Branch → Values → Bool) :
    selects guard v bs ≠ none :=
  (unconditional_iff bs v).mp ((exhaustive_iff _ _).mp h v hv) guard

end Ixion.Matching
