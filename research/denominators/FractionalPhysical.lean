import FractionalSeeds

namespace FractionalLength
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

private theorem castMono {a b : Int} (h : a≤b) : (a:F)≤(b:F) := by
  have pos := OrderedRing.nonneg_intCast_of_nonneg (R:=F) (b-a) (by omega)
  rw [Ring.intCast_sub] at pos
  grind_linarith

def unitChamber (es : List Edge) (x : Nat → F) :=
  x 0=0 ∧ (∀ e ∈ es, 1 ≤ dist x e) ∧ es.Pairwise (fun e f => dist x e+1 ≤ dist x f)

private theorem twiceFits (es : List Edge) (x : Nat → F) :
    unitChamber es x ↔ fits es (fun i => 2*x i) := by
  have d (e : Edge) : dist (fun i => 2*x i) e = 2*dist x e := by unfold dist; grind
  constructor
  · rintro ⟨z,h,s⟩
    refine ⟨by grind, fun e he => ?_, s.imp (fun {a b} h => ?_)⟩
    · have := h e he; rw [d]; grind_linarith
    · rw [d,d]; grind_linarith
  · rintro ⟨z,h,s⟩
    refine ⟨by grind_linarith, fun e he => ?_, s.imp (fun {a b} h => ?_)⟩
    · have a := h e he; rw [d] at a; grind_linarith
    · rw [d,d] at h; grind_linarith

/-- For each cardinality from seven on, a complete unit-separated chamber has
    a unique minimizer and its endpoint is a strict half-integer. -/
theorem strictly_fractional_all (n : Nat) (hn : 7≤n) :
    ∃ (es : List Edge) (x : Nat → F) (a : Int),
      es.Perm (edges (n-1)) ∧ unitChamber es x ∧ 2*x (n-1)=(a:F) ∧ a%2=1 ∧
      (¬ ∃ z : Int, x (n-1)=(z:F)) ∧
      ∀ y : Nat → F, unitChamber es y → x (n-1) ≤ y (n-1) ∧
        (y (n-1) ≤ x (n-1) → ∀ i≤n-1, y i=x i) := by
  obtain ⟨es,p,perm,⟨zero,pos,ord⟩,odd,uniq⟩ := all_from_seven F n hn
  let x := fun i => (p i : F)/2
  have half (i) : 2*x i = (p i : F) := by dsimp [x]; grind
  have de (e : Edge) : 2*dist x e = (dist p e : Int) := by
    unfold dist; rw [Ring.intCast_sub]; have := half e.1; have := half e.2; grind
  clear_value x
  have ok : unitChamber es x := by
    refine ⟨by have h := half 0; rw [zero,Ring.intCast_zero] at h; grind_linarith,
      fun e he => ?_, ord.imp (fun {a b} h => ?_)⟩
    · have a := castMono (F:=F) (pos e he)
      have b := de e; grind_linarith
    · have c := castMono (F:=F) h
      rw [Ring.intCast_add] at c
      have := de a; have := de b; grind_linarith
  refine ⟨es,x,p (n-1),perm,ok,half _,odd,?_,?_⟩
  · rintro ⟨v,hv⟩
    have eq : (((2*v : Int) : F)) = ((p (n-1) : Int) : F) := by
      rw [Ring.intCast_mul]; have := half (n-1); grind
    have a := OrderedRing.le_of_intCast_le_intCast _ _ (Std.le_of_eq eq)
    have b := OrderedRing.le_of_intCast_le_intCast _ _ (Std.le_of_eq eq.symm)
    omega
  · intro y hy
    obtain ⟨bound,rigid⟩ := uniq _ ((twiceFits es y).mp hy)
    have := half (n-1)
    refine ⟨by grind_linarith,?_⟩
    intro cap i hi
    have a := rigid (by grind_linarith) i hi
    have := half i
    grind_linarith

#check strictly_fractional_all
#print axioms strictly_fractional_all
end FractionalLength
