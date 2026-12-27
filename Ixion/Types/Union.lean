import Std

namespace Ixion.Types.Union

/-- Each ID names one distinct, resolved non-union type. Its internals are opaque.
    In particular, numeric widening does not merge alternatives. -/
inductive Ty where
  | never
  | any
  | atom (id : Nat)
  | union (left right : Ty)
  deriving Repr, DecidableEq

/-- An independent specification of membership. The extra point none distinguishes
    the open universe of any from any finite list of known alternatives. -/
def denotes (x : Option Nat) : Ty → Prop
  | .never => False
  | .any => True
  | .atom i => x = some i
  | .union a b => denotes x a ∨ denotes x b

/-- [] represents never, [i] represents a bare atom. Only lists with two or
    more elements require an actual union node in the compiler. -/
inductive Form where
  | top
  | finite (ids : List Nat)
  deriving Repr, DecidableEq

def Form.contains (x : Option Nat) : Form → Prop
  | .top => True
  | .finite ids => ∃ i ∈ ids, x = some i

def flatten : Ty → Form
  | .never => .finite []
  | .any => .top
  | .atom i => .finite [i]
  | .union a b =>
    match flatten a, flatten b with
    | .finite xs, .finite ys => .finite (xs ++ ys)
    | _, _ => .top

theorem flatten_correct (x : Option Nat) (t : Ty) :
    Form.contains x (flatten t) ↔ denotes x t := by
  induction t with
  | union a b ha hb =>
    rw [denotes, ← ha, ← hb, flatten]
    cases flatten a <;> cases flatten b <;>
      simp [Form.contains, or_and_right, exists_or]
  | _ => simp [flatten, Form.contains, denotes]

private def insertId (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js
               else if i = j then j :: js else j :: insertId i js

private theorem mem_insertId (x i : Nat) (xs : List Nat) :
    x ∈ insertId i xs ↔ x = i ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertId]
  | cons j js ih =>
    rw [insertId]
    grind

private theorem insert_sorted (i : Nat) {xs : List Nat} (h : xs.Pairwise (· < ·)) :
    (insertId i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertId]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.pairwise_cons.mp h
    rw [insertId]
    split
    · rename_i lt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hj, hs⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact lt
      · exact Nat.lt_trans lt (hj x hx)
    · split
      · exact List.pairwise_cons.mpr ⟨hj, hs⟩
      · refine List.pairwise_cons.mpr ⟨?_, ih hs⟩
        intro x hx
        rcases (mem_insertId _ _ _).mp hx with rfl | hx
        · omega
        · exact hj x hx

private theorem sorted (xs : List Nat) : (xs.foldr insertId []).Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons i xs ih => exact insert_sorted i ih

private theorem mem_sorted (i : Nat) (xs : List Nat) :
    i ∈ xs.foldr insertId [] ↔ i ∈ xs := by
  induction xs <;> simp_all [mem_insertId]

def normalize (t : Ty) : Form :=
  match flatten t with
  | .top => .top
  | .finite xs => .finite (xs.foldr insertId [])

theorem normalize_correct (x : Option Nat) (t : Ty) :
    Form.contains x (normalize t) ↔ denotes x t := by
  rw [← flatten_correct, normalize]
  cases flatten t <;> simp [Form.contains, mem_sorted]

def Canonical : Form → Prop
  | .top => True
  | .finite xs => xs.Nodup ∧ xs.Pairwise (· ≤ ·)

theorem canonical (t : Ty) : Canonical (normalize t) := by
  unfold normalize
  cases flatten t with
  | top => trivial
  | finite xs => exact ⟨(sorted xs).imp Nat.ne_of_lt, (sorted xs).imp Nat.le_of_lt⟩

theorem unique {a b : Form} (ha : Canonical a) (hb : Canonical b)
    (h : ∀ x, Form.contains x a ↔ Form.contains x b) : a = b := by
  cases a <;> cases b
  · rfl
  · simpa [Form.contains] using h none
  · simpa [Form.contains] using h none
  · simp only [Canonical] at ha hb
    congr 1
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) ha.2 hb.2
    apply (List.perm_ext_iff_of_nodup ha.1 hb.1).mpr
    intro i
    simpa [Form.contains] using h (some i)

theorem normalize_eq_iff (a b : Ty) :
    normalize a = normalize b ↔ ∀ x, denotes x a ↔ denotes x b := by
  simp only [← normalize_correct]
  exact ⟨fun h x => by rw [h], unique (canonical a) (canonical b)⟩

def ofList : List Ty → Ty
  | [] => .never
  | [t] => t
  | t :: u :: ts => .union t (ofList (u :: ts))

theorem denotes_list (x : Option Nat) (ts : List Ty) :
    denotes x (ofList ts) ↔ ∃ t ∈ ts, denotes x t := by
  induction ts with
  | nil => simp [ofList, denotes]
  | cons t ts ih =>
    cases ts with
    | nil => simp [ofList]
    | cons u us =>
      rw [ofList, denotes, ih]
      simp [or_and_right, exists_or]

def Form.toTy : Form → Ty
  | .top => .any
  | .finite xs => ofList (xs.map Ty.atom)

theorem roundtrip (f : Form) (h : Canonical f) : normalize f.toTy = f := by
  apply unique (canonical _) h
  intro x
  rw [normalize_correct]
  cases f with
  | top => trivial
  | finite xs =>
    rw [Form.toTy, denotes_list, Form.contains]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨.atom i, List.mem_map.mpr ⟨i, hi, rfl⟩, hx⟩

theorem idempotent (t : Ty) : normalize (normalize t).toTy = normalize t :=
  roundtrip _ (canonical t)

theorem permutation {xs ys : List Ty} (h : xs.Perm ys) :
    normalize (ofList xs) = normalize (ofList ys) := by
  apply (normalize_eq_iff _ _).mpr
  intro x
  simp only [denotes_list, h.mem_iff]

theorem associative (a b c : Ty) :
    normalize (.union (.union a b) c) = normalize (.union a (.union b c)) := by
  simp [normalize_eq_iff, denotes, or_assoc]

theorem commutative (a b : Ty) :
    normalize (.union a b) = normalize (.union b a) := by
  simp [normalize_eq_iff, denotes, or_comm]

theorem duplicate (a : Ty) : normalize (.union a a) = normalize a := by
  simp [normalize_eq_iff, denotes]

theorem never_identity (a : Ty) : normalize (.union a .never) = normalize a := by
  simp [normalize_eq_iff, denotes]

theorem any_absorbs (a : Ty) : normalize (.union a .any) = .top := by
  change normalize _ = normalize .any
  simp [normalize_eq_iff, denotes]

theorem top_iff (t : Ty) : normalize t = .top ↔ denotes none t := by
  change normalize t = normalize .any ↔ _
  rw [normalize_eq_iff]
  simp only [denotes, iff_true]
  refine ⟨fun h => h none, ?_⟩
  intro h x
  rw [← normalize_correct] at h ⊢
  cases he : normalize t <;> simp_all [Form.contains]

theorem bottom_iff (t : Ty) : normalize t = .finite [] ↔ ∀ x, ¬ denotes x t := by
  have zero : normalize .never = .finite [] := roundtrip (.finite []) (by simp [Canonical])
  rw [← zero]
  simp [normalize_eq_iff, denotes]

end Ixion.Types.Union
