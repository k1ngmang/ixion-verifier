import Ixion.Types.Common

namespace Ixion.Types.Remapping
open Ixion.Types.Union

/-- An exact member wins, otherwise the candidate must be unique. -/
def target (dst : List Nat) (x : Nat) : Option Nat :=
  if x ∈ dst then some x else
    match dst.filter (fun y => Common.widen y x) with
    | [y] => some y
    | _ => none

theorem target_exists (dst : List Nat) (x : Nat) :
    accepts Common.widen dst x = true ↔ ∃ y, target dst x = some y := by
  by_cases h : x ∈ dst
  · simp [target, accepts, h]
  · simp only [target, ite_eq_right h, accepts]
    cases dst.filter (fun y => Common.widen y x) with
    | nil => simp [h]
    | cons y ys => cases ys <;> simp [h]

theorem target_sound {dst : List Nat} {x y : Nat} (h : target dst x = some y) :
    y ∈ dst ∧ (x = y ∨ Common.widen y x = true) := by
  unfold target at h
  split at h
  · cases h
    exact ⟨by assumption, .inl rfl⟩
  · split at h
    · cases h
      rename_i eq
      have mem : y ∈ dst.filter (fun a => Common.widen a x) := by simp [eq]
      obtain ⟨hm, hw⟩ := List.mem_filter.mp mem
      exact ⟨hm, .inr hw⟩
    · contradiction

/-- Model Coercions.unionMapping as source/target tag pairs. Descriptors
    for unchanged alternatives are omitted from the runtime table. -/
def mapping (dst : List Nat) (src : List Nat) : List (Nat × Nat) :=
  src.filterMap fun x =>
    match target dst x with
    | some y => if x = y then none else some (x, y)
    | none => none

def convert (table : List (Nat × Nat)) (x : Nat) : Nat :=
  match table.find? (fun pair => pair.1 == x) with
  | some pair => pair.2
  | none => x

private theorem skip_other (dst src : List Nat) {z x : Nat} (ne : z ≠ x) :
    convert (mapping dst (z :: src)) x = convert (mapping dst src) x := by
  unfold mapping
  rw [List.filterMap_cons]
  cases target dst z with
  | none => rfl
  | some y =>
    by_cases h : z = y <;> simp [h, convert, ne]

theorem unchanged (dst src : List Nat) (x : Nat) (h : x ∈ dst) :
    convert (mapping dst src) x = x := by
  induction src with
  | nil => rfl
  | cons z zs ih =>
    by_cases eq : z = x
    · subst z
      simpa [mapping, target, h] using ih
    · exact (skip_other dst zs eq).trans ih

theorem convert_target (dst src : List Nat) (x y : Nat)
    (member : x ∈ src) (selected : target dst x = some y) :
    convert (mapping dst src) x = y := by
  by_cases same : x = y
  · subst y
    exact unchanged dst src x (target_sound selected).1
  induction src with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = x
    · subst z
      simp [mapping, convert, selected, same]
    · rw [skip_other dst zs eq]
      exact ih ((List.mem_cons.mp member).resolve_left (Ne.symm eq))

theorem runtime_safe {dst src : List Nat}
    (ok : assignable Common.widen (.finite dst) (.finite src) = true)
    (x : Nat) (member : x ∈ src) :
    let y := convert (mapping dst src) x
    y ∈ dst ∧ (x = y ∨ Common.widen y x = true) := by
  obtain ⟨y, selected⟩ := (target_exists dst x).mp (List.all_eq_true.mp ok x member)
  dsimp only
  rw [convert_target dst src x y member selected]
  exact target_sound selected

end Ixion.Types.Remapping
