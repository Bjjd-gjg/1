import Std

namespace EightSlidingPair
open Std Lean.Grind
variable {F : Type} [CommRing F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

/-- Unit separation of all 28 labelled positive distances, in order from zero. -/
def chamber (x : Fin 8 → F) : Prop :=
  x 0 = 0 ∧
  0 + 1 ≤ (x 2 - x 1) ∧
  (x 2 - x 1) + 1 ≤ (x 6 - x 5) ∧
  (x 6 - x 5) + 1 ≤ (x 1 - x 0) ∧
  (x 1 - x 0) + 1 ≤ (x 2 - x 0) ∧
  (x 2 - x 0) + 1 ≤ (x 4 - x 3) ∧
  (x 4 - x 3) + 1 ≤ (x 5 - x 4) ∧
  (x 5 - x 4) + 1 ≤ (x 6 - x 4) ∧
  (x 6 - x 4) + 1 ≤ (x 7 - x 6) ∧
  (x 7 - x 6) + 1 ≤ (x 7 - x 5) ∧
  (x 7 - x 5) + 1 ≤ (x 5 - x 3) ∧
  (x 5 - x 3) + 1 ≤ (x 6 - x 3) ∧
  (x 6 - x 3) + 1 ≤ (x 7 - x 4) ∧
  (x 7 - x 4) + 1 ≤ (x 3 - x 2) ∧
  (x 3 - x 2) + 1 ≤ (x 3 - x 1) ∧
  (x 3 - x 1) + 1 ≤ (x 7 - x 3) ∧
  (x 7 - x 3) + 1 ≤ (x 3 - x 0) ∧
  (x 3 - x 0) + 1 ≤ (x 4 - x 2) ∧
  (x 4 - x 2) + 1 ≤ (x 4 - x 1) ∧
  (x 4 - x 1) + 1 ≤ (x 4 - x 0) ∧
  (x 4 - x 0) + 1 ≤ (x 5 - x 2) ∧
  (x 5 - x 2) + 1 ≤ (x 5 - x 1) ∧
  (x 5 - x 1) + 1 ≤ (x 6 - x 2) ∧
  (x 6 - x 2) + 1 ≤ (x 6 - x 1) ∧
  (x 6 - x 1) + 1 ≤ (x 5 - x 0) ∧
  (x 5 - x 0) + 1 ≤ (x 6 - x 0) ∧
  (x 6 - x 0) + 1 ≤ (x 7 - x 2) ∧
  (x 7 - x 2) + 1 ≤ (x 7 - x 1) ∧
  (x 7 - x 1) + 1 ≤ (x 7 - x 0)

def moving (t : F) (i : Fin 8) : F :=
  match i.val with
  | 0 => 0
  | 1 => t
  | 2 => t + 1
  | 3 => 26
  | 4 => 32
  | 5 => 39
  | 6 => 41
  | _ => 51

theorem bounds (x : Fin 8 → F) (hc : chamber x) :
    51 ≤ x 7 ∧ (x 7 ≤ 51 → x 0 = 0 ∧ x 2 = x 1 + 1 ∧ x 3 = 26 ∧
      x 4 = 32 ∧ x 5 = 39 ∧ x 6 = 41 ∧ x 7 = 51 ∧ 3 ≤ x 1 ∧ x 1 ≤ 4) := by
  have h0 : x 0 = 0 := hc.1
  have h1 : 0 + 1 ≤ (x 2 - x 1) := hc.2.1
  have h2 : (x 2 - x 1) + 1 ≤ (x 6 - x 5) := hc.2.2.1
  have h3 : (x 6 - x 5) + 1 ≤ (x 1 - x 0) := hc.2.2.2.1
  have h4 : (x 1 - x 0) + 1 ≤ (x 2 - x 0) := hc.2.2.2.2.1
  have h5 : (x 2 - x 0) + 1 ≤ (x 4 - x 3) := hc.2.2.2.2.2.1
  have h6 : (x 4 - x 3) + 1 ≤ (x 5 - x 4) := hc.2.2.2.2.2.2.1
  have h8 : (x 6 - x 4) + 1 ≤ (x 7 - x 6) := hc.2.2.2.2.2.2.2.2.1
  have h10 : (x 7 - x 5) + 1 ≤ (x 5 - x 3) := hc.2.2.2.2.2.2.2.2.2.2.1
  have h14 : (x 3 - x 2) + 1 ≤ (x 3 - x 1) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : (x 7 - x 3) + 1 ≤ (x 3 - x 0) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h18 : (x 4 - x 2) + 1 ≤ (x 4 - x 1) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h21 : (x 5 - x 2) + 1 ≤ (x 5 - x 1) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h22 : (x 5 - x 1) + 1 ≤ (x 6 - x 2) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h23 : (x 6 - x 2) + 1 ≤ (x 6 - x 1) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h27 : (x 7 - x 2) + 1 ≤ (x 7 - x 1) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hc
  constructor
  · grind_linarith
  · intro cap
    repeat' apply And.intro
    all_goals grind_linarith

theorem segment (t : F) (lo : 3 ≤ t) (hi : t ≤ 4) : chamber (moving t) := by
  have h0 : moving t 0 = 0 := rfl
  have h1 : moving t 1 = t := rfl
  have h2 : moving t 2 = t + 1 := rfl
  have h3 : moving t 3 = 26 := rfl
  have h4 : moving t 4 = 32 := rfl
  have h5 : moving t 5 = 39 := rfl
  have h6 : moving t 6 = 41 := rfl
  have h7 : moving t 7 = 51 := rfl
  unfold chamber
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  repeat' apply And.intro
  all_goals grind_linarith

/-- The whole minimum face in physical coordinates. -/
theorem minimum_iff (x : Fin 8 → F) :
    (chamber x ∧ x 7 = 51) ↔ ∃ t : F, 3 ≤ t ∧ t ≤ 4 ∧ x = moving t := by
  constructor
  · rintro ⟨hc, hlen⟩
    obtain ⟨h0,h2,h3,h4,h5,h6,_,lo,hi⟩ := (bounds x hc).2 (by grind_linarith)
    refine ⟨x 1, lo, hi, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact rfl
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact hlen
  · rintro ⟨t,lo,hi,rfl⟩
    exact ⟨segment t lo hi,rfl⟩

/-- Fixing every other mark on this minimum face fixes the remaining mark as well. -/
theorem individually_pinned (x y : Fin 8 → F) (k : Fin 8)
    (hx : chamber x ∧ x 7 = 51) (hy : chamber y ∧ y 7 = 51)
    (same : ∀ j, j ≠ k → x j = y j) : x = y := by
  obtain ⟨s, _, _, rfl⟩ := (minimum_iff x).1 hx
  obtain ⟨t, _, _, rfl⟩ := (minimum_iff y).1 hy
  suffices eq : s = t by rw [eq]
  by_cases h : (1 : Fin 8) = k
  · have h2 : (2 : Fin 8) ≠ k := by rw [← h]; decide
    have eq : s + 1 = t + 1 := same 2 h2
    grind_linarith
  · exact same 1 h

end EightSlidingPair
#check EightSlidingPair.bounds
#check EightSlidingPair.minimum_iff
#print axioms EightSlidingPair.bounds
#print axioms EightSlidingPair.minimum_iff
#check EightSlidingPair.individually_pinned
#print axioms EightSlidingPair.individually_pinned
