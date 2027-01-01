import Ixion.Types.Assignability
import Ixion.Types.Widening

namespace Ixion.Types.Common
open Ixion.Types.Union

/-- Numeric atoms use their rank (char, int, float, double). IDs ≥ 4
    represent other resolved types. A union is not itself a numeric operand. -/
def eligible : Form → Bool
  | .finite [] => true
  | .finite [i] => i < 4
  | _ => false

def widen (dst src : Nat) : Bool := decide (src ≤ dst ∧ dst < 4)

theorem widen_agrees (dst src : Numeric) :
    widen (rank dst) (rank src) = canWiden dst src := by
  cases dst <;> cases src <;> rfl

def collect (ts : List Form) := normalize (ofList (ts.map Form.toTy))

def common (ts : List Form) : Form :=
  let joined := collect ts
  if ts.all eligible then
    match joined with
    | .finite xs => .finite xs.max?.toList
    | .top => .top
  else joined

theorem permutation_invariant {xs ys : List Form} (h : xs.Perm ys) :
    common xs = common ys := by
  have eq : collect xs = collect ys := Union.permutation (h.map Form.toTy)
  simp only [common, eq, h.all_eq (f := eligible)]

theorem collected (x : Option Nat) (ts : List Form) :
    Form.contains x (collect ts) ↔ ∃ t ∈ ts, Form.contains x t := by
  rw [collect, normalize_correct, denotes_list]
  have spec (t : Form) : denotes x t.toTy ↔ Form.contains x t := by
    cases t with
    | top => trivial
    | finite xs =>
      rw [Form.toTy, denotes_list, Form.contains]
      constructor
      · rintro ⟨a, ha, h⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨.atom i, List.mem_map.mpr ⟨i, hi, rfl⟩, h⟩
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact ⟨t, ht, (spec t).mp h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t.toTy, List.mem_map.mpr ⟨t, ht, rfl⟩, (spec t).mpr h⟩

private theorem numeric_bound {i : Nat} {t : Form}
    (ok : eligible t = true) (mem : Form.contains (some i) t) : i < 4 := by
  match t with
  | .top | .finite [] | .finite (_ :: _ :: _) => simp [eligible, Form.contains] at *
  | .finite [a] =>
    simp [Form.contains] at mem
    simpa [eligible, mem] using ok

theorem common_accepts {ts : List Form} {t : Form} (ht : t ∈ ts) :
    assignable widen (common ts) t = true := by
  have incl (x : Option Nat) (h : Form.contains x t) : Form.contains x (collect ts) :=
    (collected x ts).mpr ⟨t, ht, h⟩
  unfold common
  cases hc : collect ts with
  | top => simp [to_any]
  | finite xs =>
    cases t with
    | top =>
      have := incl none trivial
      simp [hc, Form.contains] at this
    | finite src =>
      have sub : src ⊆ xs := by
        intro i hi
        have := incl (some i) ⟨i, hi, rfl⟩
        simpa [hc, Form.contains] using this
      dsimp only
      split
      · rename_i all
        cases hm : xs.max? with
        | none =>
          have := List.max?_eq_none_iff.mp hm
          subst xs
          exact exact_subset widen sub
        | some m =>
          obtain ⟨mem, le⟩ := List.max?_eq_some_iff.mp hm
          have hi : Form.contains (some m) (collect ts) := by
            rw [hc]
            exact ⟨m, mem, rfl⟩
          obtain ⟨u, hu, hm'⟩ := (collected _ _).mp hi
          have bound := numeric_bound (List.all_eq_true.mp all u hu) hm'
          rw [assignable, List.all_eq_true]
          intro i h
          simp [accepts, widen, le i (sub h), bound]
      · exact exact_subset widen sub

private theorem collect_ext {xs ys : List Form}
    (h : ∀ x, (∃ t ∈ xs, Form.contains x t) ↔ ∃ t ∈ ys, Form.contains x t) :
    collect xs = collect ys := by
  refine unique (canonical _) (canonical _) (fun x => ?_)
  exact (collected x xs).trans ((h x).trans (collected x ys).symm)

theorem ignores_never (ts : List Form) : common (.finite [] :: ts) = common ts := by
  have h : collect (.finite [] :: ts) = collect ts := by
    apply collect_ext
    intro x
    simp [Form.contains, or_and_right, exists_or]
  simp [common, h, eligible]

theorem any_absorbs (ts : List Form) : common (.top :: ts) = .top :=
  (from_any widen _).mp (common_accepts (List.mem_cons_self ..))

theorem duplicate (t : Form) (ts : List Form) : common (t :: t :: ts) = common (t :: ts) := by
  have h : collect (t :: t :: ts) = collect (t :: ts) := by
    apply collect_ext
    intro x
    simp
  unfold common
  rw [h]
  simp

/-- Joining the first two branches would widen int to float too soon.
    A later Boolean branch forces a union that must retain both numeric IDs. -/
theorem pairwise_loses_alternative :
    common [.finite [1], .finite [2], .finite [4]] = .finite [1, 2, 4] ∧
    common [common [.finite [1], .finite [2]], .finite [4]] = .finite [2, 4] := by
  decide

end Ixion.Types.Common
