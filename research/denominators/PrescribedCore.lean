import Std

namespace PrescribedCore
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- A chain of doubled coordinates with its endpoint difference trapped between
    the two unit-spaced frame comparisons has a uniquely determined start. -/
theorem closedChain (x : Nat → F) (c g : F) (k : Nat)
    (steps : ∀ j<k, (x j-(c+1))+1 ≤ x (j+1)-x j ∧
        (x (j+1)-x j)+1 ≤ x j-(c-1))
    (lo : (g-1)+1 ≤ x k-x 0) (hi : (x k-x 0)+1 ≤ g+1) :
    ((2:F)^k-1)*(x 0-c)=g ∧ ∀ j≤k, x j-c=2^j*(x 0-c) := by
  have chain (j : Nat) (hj : j≤k) : x j-c=2^j*(x 0-c) := by
    induction j with
    | zero => grind
    | succ j ih =>
      have last := steps j (by omega)
      have prev := ih (by omega)
      have eq : x (j+1)-c=2*(x j-c) := by grind_linarith
      rw [eq,prev,Semiring.pow_succ]; grind
  have eq := chain k (by omega)
  exact ⟨by grind,chain⟩

/-- Quantitative endpoint transfer, given the old coordinate stability bound
    and the two necessary inequalities from the enlarged labelled order. -/
theorem transfer (L v A K l u m w : F) (minimal : L≤l) (strict : K<2*A)
    (stable : u-v≤K*(l-L)) (raised : A*(l+1)-1≤m) (last : 2*m-u+1≤w) :
    2*(A*(L+1)-1)-v+1 ≤ w ∧ (w ≤ 2*(A*(L+1)-1)-v+1 →
      l=L ∧ m=A*(L+1)-1 ∧ u=v ∧ w=2*m-u+1) := by
  have delta : (2*A-K)*(l-L) ≤ w-(2*(A*(L+1)-1)-v+1) := by grind
  have nonneg : 0≤(2*A-K)*(l-L) := by
    have a : (0:F)<2*A-K := by grind_linarith
    by_cases eq : l=L
    · grind
    · have p := OrderedRing.mul_lt_mul_of_pos_left (by grind_linarith : (0:F)<l-L) a
      grind
  refine ⟨by grind_linarith,?_⟩
  intro cap
  have eq : l=L := by
    by_cases ne : l=L
    · exact ne
    · have p := OrderedRing.mul_lt_mul_of_pos_left (by grind_linarith : (0:F)<l-L)
          (by grind_linarith : (0:F)<2*A-K)
      grind
  subst l
  grind

#print axioms closedChain
#print axioms transfer
end PrescribedCore
