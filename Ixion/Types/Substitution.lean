import Ixion.Types.Structural

namespace Ixion.Types.Structural

/-- A missing map entry leaves its parameter unchanged. Replacements are
    simultaneous, so even self-referential entries are looked up only once. -/
abbrev Subst := Param → Ty

def replace (key : Param) (value : Ty) : Subst :=
  fun p => if p = key then value else .param p

mutual
  def subst (σ : Subst) : Ty → Ty
    | .param p => σ p
    | .list a => .list (subst σ a)
    | .tuple a xs => .tuple (subst σ a) (substArgs σ xs)
    | .fn xs r => .fn (substArgs σ xs) (subst σ r)
    | .applied d xs => .applied d (substArgs σ xs)
    | t => t
  def substArgs (σ : Subst) : Args → Args
    | .nil => .nil
    | .cons t ts => .cons (subst σ t) (substArgs σ ts)
end

theorem single_lookup (σ : Subst) (p : Param) :
    subst σ (.param p) = σ p := by simp [subst]

theorem owner_isolation {p q : Param} (h : p.owner ≠ q.owner) (v : Ty) :
    subst (replace p v) (.param q) = .param q := by
  simp [subst, replace, show q ≠ p from fun eq => h (congrArg Param.owner eq.symm)]

mutual
  theorem subst_identity (t : Ty) : subst Ty.param t = t := by
    cases t <;> simp [subst, subst_identity, args_identity]
  theorem args_identity (ts : Args) : substArgs Ty.param ts = ts := by
    cases ts <;> simp [substArgs, subst_identity, args_identity]
end

def compose (τ σ : Subst) : Subst := fun p => subst τ (σ p)

mutual
  theorem subst_compose (τ σ : Subst) (t : Ty) :
      subst τ (subst σ t) = subst (compose τ σ) t := by
    cases t <;> simp [subst, subst_compose, args_compose, compose]
  theorem args_compose (τ σ : Subst) (ts : Args) :
      substArgs τ (substArgs σ ts) = substArgs (compose τ σ) ts := by
    cases ts <;> simp [substArgs, subst_compose, args_compose]
end

/- A resolved substitution neither introduces nor repairs unknown references. -/
mutual
  theorem subst_resolved (σ : Subst) (h : ∀ p, resolved (σ p) = true) (t : Ty) :
      resolved (subst σ t) = resolved t := by
    cases t <;> simp [subst, resolved, h, subst_resolved σ h, args_resolved σ h]
  theorem args_resolved (σ : Subst) (h : ∀ p, resolved (σ p) = true) (ts : Args) :
      allResolved (substArgs σ ts) = allResolved ts := by
    cases ts <;> simp [substArgs, allResolved, subst_resolved σ h, args_resolved σ h]
end

private theorem widen_preserved (σ : Subst) (a b : Ty) (h : widens a b = true) :
    widens (subst σ a) (subst σ b) = true := by
  cases a <;> cases b <;> first | exact h | contradiction

theorem subst_assignable (σ : Subst) (valid : ∀ p, resolved (σ p) = true)
    {dst src : Ty} (h : assignable dst src = true) :
    assignable (subst σ dst) (subst σ src) = true := by
  obtain ⟨hd, hs⟩ := resolved_both h
  simp only [assignable, subst_resolved σ valid, hd, hs, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ((h | h) | h) | h
  · subst src
    exact .inl (.inl (.inl rfl))
  · subst src
    exact .inl (.inl (.inr rfl))
  · subst dst
    exact .inl (.inr rfl)
  · exact .inr (widen_preserved σ dst src h)

end Ixion.Types.Structural
