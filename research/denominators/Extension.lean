import Std
namespace RulerLift
open Std Lean.Grind

variable {F : Type} [CommRing F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- The old order is imposed by C. In the enlarged order, every old distance
    precedes each distance to the new endpoint, and the new distances are in
    reverse order of their old mark indices. -/
def extended (k : Nat) (C : (Nat → F) → Prop) (x : Nat → F) (z : F) : Prop :=
  C x ∧ (∀ i j h : Nat, i < j → j ≤ k → h ≤ k → (x j-x i)+1 ≤ z-x h) ∧
  (∀ i j : Nat, i < j → j ≤ k → (z-x j)+1 ≤ z-x i)

def anchoredOrder (k : Nat) (C : (Nat → F) → Prop) : Prop :=
  ∀ x, C x → x 0=0 ∧ ∀ i j : Nat, i<j → j≤k → x i+1 ≤ x j

theorem extended_iff {k : Nat} (hk : 0<k) {C : (Nat → F) → Prop}
    (ord : anchoredOrder k C) (x : Nat → F) (z : F) :
    extended k C x z ↔ C x ∧ 2*x k+1 ≤ z := by
  constructor
  · rintro ⟨hc, cross, _⟩
    have h := cross 0 k k hk (by omega) (by omega)
    have zero := (ord x hc).1
    exact ⟨hc, by grind_linarith⟩
  · rintro ⟨hc,hz⟩
    obtain ⟨zero,inc⟩ := ord x hc
    have bounds (i : Nat) (hi : i≤k) : 0 ≤ x i ∧ x i ≤ x k := by
      constructor
      · by_cases e : i=0
        · rw [e,zero]; exact Std.le_refl _
        · have g := inc 0 i (by omega) hi; grind_linarith
      · by_cases e : i=k
        · rw [e]; exact Std.le_refl _
        · have g := inc i k (by omega) (by omega); grind_linarith
    refine ⟨hc, ?_, ?_⟩
    · intro i j h ij jk hk'
      have a := (bounds i (by omega)).1
      have b := (bounds j jk).2
      have c := (bounds h hk').2
      grind_linarith
    · intro i j ij jk
      have g := inc i j ij jk
      grind_linarith

def minimumAt (C : (Nat → F) → Prop) (k : Nat) (x : Nat → F) : Prop :=
  C x ∧ ∀ y, C y → x k ≤ y k

def extreme (C : (Nat → F) → Prop) (k : Nat) (x : Nat → F) : Prop :=
  ∀ a b, C a → C b → (∀ i≤k, a i+b i=x i+x i) → ∀ i≤k, a i=b i

theorem optimal_face {k : Nat} (hk : 0<k) {C : (Nat → F) → Prop}
    (ord : anchoredOrder k C) (x : Nat → F) (z : F) :
    (extended k C x z ∧ ∀ y w, extended k C y w → z ≤ w) ↔
    (minimumAt C k x ∧ z=2*x k+1) := by
  have e := extended_iff hk ord
  constructor
  · rintro ⟨ok,best⟩
    obtain ⟨hx,lower⟩ := (e x z).mp ok
    have upper := best x (2*x k+1) ((e _ _).mpr ⟨hx,Std.le_refl _⟩)
    refine ⟨⟨hx,?_⟩,by grind_linarith⟩
    intro y hy
    have b := best y (2*y k+1) ((e _ _).mpr ⟨hy,Std.le_refl _⟩)
    grind_linarith
  · rintro ⟨⟨hx,best⟩,rfl⟩
    refine ⟨(e _ _).mpr ⟨hx,Std.le_refl _⟩,?_⟩
    intro y w hw
    obtain ⟨hy,b⟩ := (e y w).mp hw
    have a := best y hy
    grind_linarith

theorem preserves_vertex {k : Nat} (hk : 0<k) {C : (Nat → F) → Prop}
    (ord : anchoredOrder k C) (x : Nat → F) (vertex : extreme C k x) :
    ∀ a b u v, extended k C a u → extended k C b v →
      (∀ i≤k, a i+b i=x i+x i) → u+v=(2*x k+1)+(2*x k+1) →
      (∀ i≤k, a i=b i) ∧ u=v := by
  intro a b u v ha hb mid last
  obtain ⟨ca,la⟩ := (extended_iff hk ord a u).mp ha
  obtain ⟨cb,lb⟩ := (extended_iff hk ord b v).mp hb
  have oldEq := vertex a b ca cb mid
  have eq := oldEq k (by omega)
  have same := mid k (by omega)
  exact ⟨oldEq,by grind_linarith⟩

#print axioms extended_iff
#print axioms optimal_face
#print axioms preserves_vertex
end RulerLift
