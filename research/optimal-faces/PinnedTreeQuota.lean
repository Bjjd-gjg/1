import Std

namespace PinnedTreeQuota

abbrev Edge := Nat × Nat

/-- A leaf elimination order. The parent need not occur later, allowing forests. -/
inductive LeafOrder : List Edge → Prop
  | nil : LeafOrder []
  | cons {u v : Nat} {rest : List Edge} (hne : u ≠ v)
      (fresh : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u) (tail : LeafOrder rest) :
      LeafOrder ((u,v) :: rest)

def recipient (choice : Edge → Bool) (e : Edge) : Nat :=
  if choice e then e.1 else e.2

def load (edges : List Edge) (choice : Edge → Bool) (v : Nat) : Nat :=
  match edges with
  | [] => 0
  | e :: rest => (if recipient choice e = v then 1 else 0) + load rest choice v

private theorem load_absent (es : List Edge) (choice : Edge → Bool) (u : Nat)
    (fresh : ∀ e ∈ es, e.1 ≠ u ∧ e.2 ≠ u) : load es choice u = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := fresh e (by simp)
    have hr := ih (fun f hf => fresh f (by simp [hf]))
    cases hz : choice e <;> simp [load, recipient, hz, he.1, he.2, hr]

/-- Orienting each tree edge toward its quota recipient is uniquely determined
    by the full vector of quotas. This includes disconnected forests. -/
theorem unique_on_forest {es : List Edge} (order : LeafOrder es) (f g : Edge → Bool)
    (same : ∀ v, load es f v = load es g v) : ∀ e ∈ es, f e = g e := by
  induction order with
  | nil => simp
  | @cons u v rest hne fresh _ ih =>
    have hf := load_absent rest f u fresh
    have hg := load_absent rest g u fresh
    have atLeaf := same u
    have head : f (u,v) = g (u,v) := by
      cases h₁ : f (u,v) <;> cases h₂ : g (u,v) <;>
        simp_all [load, recipient, Ne.symm hne]
    have atHead : recipient f (u,v) = recipient g (u,v) := by simp [recipient, head]
    have restEq : ∀ w, load rest f w = load rest g w := by
      intro w
      have eq := same w
      simp only [load, atHead] at eq
      omega
    intro e he
    rcases List.mem_cons.mp he with eq | inside
    · subst e
      exact head
    · exact ih restEq e inside

end PinnedTreeQuota

#check PinnedTreeQuota.unique_on_forest
#print axioms PinnedTreeQuota.unique_on_forest
