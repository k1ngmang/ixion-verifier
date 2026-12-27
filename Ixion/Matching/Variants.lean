import Ixion.Matching.Boolean

namespace Ixion.Matching.Variants

/-- A sum of Boolean products. A constructor with a never field has no values.
    IDs are local to a single resolved declaration. -/
structure Ctor where
  id : Nat
  width : Nat
  hasNever : Bool

inductive Pat where
  | wild
  | arm (id : Nat) (fields : Row)

def Fits (p : Pat) (c : Ctor) (v : Values) : Prop :=
  match p with
  | .wild => True
  | .arm id fields => id = c.id ∧ Matches fields v

def project (c : Ctor) : Pat → Option Row
  | .wild => some (List.replicate c.width none)
  | .arm id fields => if id = c.id then some fields else none

theorem projection (c : Ctor) (v : Values) (hv : v.length = c.width) (ps : List Pat) :
    Covered (ps.filterMap (project c)) v ↔ ∃ p ∈ ps, Fits p c v := by
  induction ps with
  | nil => simp [Covered]
  | cons p ps ih =>
    unfold Covered at *
    cases p with
    | wild => simp [project, Fits, or_and_right, exists_or, wildcard, hv]
    | arm id fields =>
      simp [project, Fits] at ih
      by_cases h : id = c.id <;>
        simp [project, Fits, h, or_and_right, exists_or, ih]

def exhaustive (ctors : List Ctor) (ps : List Pat) : Bool :=
  ctors.all fun c => c.hasNever ||
    !useful (ps.filterMap (project c)) (List.replicate c.width none)

def Inhabits (c : Ctor) (v : Values) := c.hasNever = false ∧ v.length = c.width

theorem exhaustive_iff_all (ctors : List Ctor) (ps : List Pat) :
    exhaustive ctors ps = true ↔
      ∀ c ∈ ctors, ∀ v, Inhabits c v → ∃ p ∈ ps, Fits p c v := by
  simp only [exhaustive, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', exhaustive_iff]
  constructor
  · intro h c hc v hv
    rcases h c hc with impossible | covered
    · simp [hv.1] at impossible
    · exact (projection c v hv.2 ps).mp (covered v hv.2)
  · intro h c hc
    cases hn : c.hasNever with
    | true => exact Or.inl rfl
    | false =>
      right
      intro v hv
      exact (projection c v hv ps).mpr (h c hc v ⟨hn, hv⟩)

theorem drop_uninhabited (ctors : List Ctor) (ps : List Pat) :
    exhaustive (ctors.filter (fun c => !c.hasNever)) ps = exhaustive ctors ps := by
  apply Bool.eq_iff_iff.mpr
  rw [exhaustive_iff_all, exhaustive_iff_all]
  constructor
  · intro h c hc v hv
    exact h c (List.mem_filter.mpr ⟨hc, by simp [hv.1]⟩) v hv
  · intro h c hc
    exact h c (List.mem_filter.mp hc).1

end Ixion.Matching.Variants
