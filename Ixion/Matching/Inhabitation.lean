import Std

namespace Ixion.Matching.Inhabitation

/-- A type is a choice of constructors. A constructor is a product of field
    references. No constructors means never. An empty product is a base case.
    A concrete instance of a generic declaration needs its own ID. -/
abbrev Graph := Nat → List (List Nat)

/-- Independent specification by finite constructor-tree height. -/
def builds (g : Graph) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i => (g i).any (fun fields => fields.all (builds g n))

def InhabitedAt (g : Graph) (i : Nat) := ∃ n, builds g n i = true

/-- Path-local cycle detection as in PatternChecker.inhabitable. With no
    budget left, the compiler conservatively retains the current type.
    Using false at the cutoff gives a lower bound for the same search. -/
def search (g : Graph) (cutoff : Bool) : Nat → List Nat → Nat → Bool
  | 0, _, _ => cutoff
  | n+1, path, i =>
    !(path.contains i) &&
      (g i).any (fun fields => fields.all (search g cutoff n (i :: path)))

theorem monotone (g : Graph) (n i : Nat) (h : builds g n i = true) :
    builds g (n+1) i = true := by
  induction n generalizing i with
  | zero => simp [builds] at h
  | succ n ih =>
    rw [builds, List.any_eq_true] at h ⊢
    obtain ⟨fields, member, children⟩ := h
    refine ⟨fields, member, List.all_eq_true.mpr ?_⟩
    exact fun j hj => ih j (List.all_eq_true.mp children j hj)

theorem lower (g : Graph) (fuel : Nat) (path : List Nat) (i : Nat)
    (h : search g false fuel path i = true) : builds g fuel i = true := by
  induction fuel generalizing path i with
  | zero => simp [search] at h
  | succ n ih =>
    rw [search, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨_, fields, member, children⟩ := h
    rw [builds, List.any_eq_true]
    refine ⟨fields, member, List.all_eq_true.mpr ?_⟩
    exact fun j hj => ih _ j (List.all_eq_true.mp children j hj)

/-- Ancestors cannot be built within the remaining height. If the root can
    be built at a smaller height, shrink the witness before extending the path. -/
private theorem upper_aux (g : Graph) (height fuel : Nat) (path : List Nat) (i : Nat)
    (h : builds g height i = true)
    (blocked : ∀ j ∈ path, builds g height j = false) :
    search g true fuel path i = true := by
  induction height generalizing fuel path i with
  | zero => simp [builds] at h
  | succ n ih =>
    have smaller : ∀ j ∈ path, builds g n j = false := by
      intro j hj
      rw [← Bool.not_eq_true]
      exact fun pos => absurd (monotone g n j pos) (by simp [blocked j hj])
    by_cases short : builds g n i = true
    · exact ih fuel path i short smaller
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have fresh : i ∉ path := fun hi => by simp [blocked i hi] at h
      rw [search, Bool.and_eq_true, List.any_eq_true]
      rw [builds, List.any_eq_true] at h
      obtain ⟨fields, member, children⟩ := h
      refine ⟨by simp [fresh], fields, member, List.all_eq_true.mpr ?_⟩
      intro j hj
      apply ih fuel (i :: path) j (List.all_eq_true.mp children j hj)
      intro k hk
      rcases List.mem_cons.mp hk with rfl | member
      · simpa using short
      · exact smaller k member

theorem upper (g : Graph) (fuel i : Nat) (h : InhabitedAt g i) :
    search g true fuel [] i = true := by
  obtain ⟨height, witness⟩ := h
  exact upper_aux g height fuel [] i witness (by simp)

theorem safe_to_omit (g : Graph) (fuel i : Nat) (h : search g true fuel [] i = false) :
    ¬ InhabitedAt g i := by
  intro val
  simp [upper g fuel i val] at h

end Ixion.Matching.Inhabitation
