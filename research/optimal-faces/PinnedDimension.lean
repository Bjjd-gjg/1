import Std

namespace PinnedDimension
open Std Lean.Grind

variable {F : Type} [CommRing F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]
variable {n : Nat}

abbrev Edge (n : Nat) := Fin n × Fin n
def forward (e : Edge n) := e.1 ≤ e.2
def dist (z : Fin n → F) (e : Edge n) := z e.2 - z e.1

/-- Comparisons with loops encode the separation from zero. The intended
    center has distinct positive lengths and increasing physical marks. -/
def chamber (z x : Fin n → F) :=
  ∀ e f : Edge n, forward e → forward f → dist z e < dist z f →
    dist x e + 1 ≤ dist x f

/-- All ordered physical comparisons survive a simultaneous motion. The
    hypotheses separate unit gaps from comparisons with one unit of slack. -/
theorem cube_feasible (z v : Fin n → F)
    (bound : ∀ i, -1 ≤ 4 * v i ∧ 4 * v i ≤ 1)
    (gaps : ∀ e f, forward e → forward f → dist z e < dist z f →
      (dist z e + 1 = dist z f ∧ dist v e = dist v f) ∨
      dist z e + 2 ≤ dist z f) :
    chamber z (fun i => z i + v i) := by
  intro e f he hf h
  have b₁ := bound e.1
  have b₂ := bound e.2
  have b₃ := bound f.1
  have b₄ := bound f.2
  rcases gaps e f he hf h with ht | hs
  · rcases ht with ⟨h₁,h₂⟩
    unfold dist at *
    grind_linarith
  · unfold dist at *
    grind_linarith

/-- The two physical brackets enforce the triple equation for any competing
    ruler once the two anchor positions have been fixed. -/
theorem triple_forced (z x : Fin n → F) (fit : chamber z x)
    (a b u v w : Fin n) (hab : a ≤ v ∧ b ≤ v) (huw : u ≤ w)
    (ha : z a = 1) (hb : z b = 3) (triple : z w = z u + z v - 2)
    (anchors : x a = 1 ∧ x b = 3) : x w = x u + x v - 2 := by
  have low := fit (b,v) (u,w) hab.2 huw (by unfold dist; grind)
  have high := fit (u,w) (a,v) huw hab.1 (by unfold dist; grind)
  unfold dist at low high
  grind

/-- The binary frame is optimal and equality fixes every earlier mark. -/
theorem frame_rigidity (reference competitor : Nat → F) (depth : Nat)
    (start : reference 0 = competitor 0)
    (step : ∀ i < depth, reference (i+1) = 2 * reference i + 1 ∧
                          2 * competitor i + 1 ≤ competitor (i+1)) :
    reference depth ≤ competitor depth ∧
    (competitor depth ≤ reference depth → ∀ j ≤ depth, competitor j = reference j) := by
  induction depth with
  | zero =>
    constructor
    · grind
    · intro _ j hj
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact start.symm
  | succ d ih =>
    obtain ⟨previous, rigid⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨hr,hc⟩ := step d (by omega)
    constructor
    · grind_linarith
    · intro cap j hj
      have atD : competitor d ≤ reference d := by grind_linarith
      by_cases h : j ≤ d
      · exact rigid atD j h
      · have : j = d+1 := by omega
        grind

end PinnedDimension

#check PinnedDimension.cube_feasible
#check PinnedDimension.triple_forced
#check PinnedDimension.frame_rigidity
#print axioms PinnedDimension.cube_feasible
#print axioms PinnedDimension.triple_forced
#print axioms PinnedDimension.frame_rigidity
