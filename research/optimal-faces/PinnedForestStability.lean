import Std

namespace PinnedForestStability

/-- A finite forest is formed by placing a root above a forest and adjoining
    the remaining trees as siblings. Each root carries a nonnegative charge. -/
inductive Forest where
  | empty
  | node (charge : Nat) (children siblings : Forest)

structure Totals where
  roots : Nat
  active : Nat
  charge : Nat

def totals : Forest → Totals
  | .empty => ⟨0, 0, 0⟩
  | .node w below after =>
    let b := totals below
    let a := totals after
    let p := 3*w+b.roots-1
    ⟨p+a.roots, (if p>0 then 1 else 0)+b.active+a.active, w+b.charge+a.charge⟩

/-- The root terms not cancelled in the telescoping proof are retained. -/
theorem forest_budget (f : Forest) :
    (totals f).active + (totals f).roots ≤ 3*(totals f).charge := by
  induction f with
  | empty => decide
  | node w below after hb ha =>
    simp only [totals] at ⊢
    split <;> omega

/-- Once a surviving group enforces the order of anchor displacements, any
    family of removed triples has a simultaneous lift respecting both brackets. -/
theorem lift_brackets {F I : Type} [Lean.Grind.CommRing F] [LE F] [LT F]
    [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]
    (u w : F) (hu : u ≤ w) (a b : I → F) :
    ∃ c : I → F, ∀ i, u ≤ a i+b i-c i ∧ a i+b i-c i ≤ w := by
  refine ⟨fun i => a i+b i-u, ?_⟩
  intro i
  grind

end PinnedForestStability

#check PinnedForestStability.forest_budget
#check PinnedForestStability.lift_brackets
#print axioms PinnedForestStability.forest_budget
#print axioms PinnedForestStability.lift_brackets
