import Sharpness

namespace EightMark
open Std Lean.Grind RulerCover RulerLP
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

private theorem best_in_chamber {l : List Edge} (hl : legal l) {x : Nat → F}
    (hx : inOrder l.toArray x) (best : shortestFor l.toArray x) : shortest x := by
  intro k hk h
  have eq := unique_order x k l hk hl h hx
  simpa [eq] using best

private theorem mark_bounds {x : Nat → F} (s : Separated 8 x) (zero : x 0 = 0)
    (short : x 7 < 40) (k : Nat) (hk : k < 8) : 0 ≤ x k ∧ x k < 40 := by
  constructor
  · by_cases eq : k = 0
    · rw [eq, zero]; exact Std.le_refl _
    · have h := s.positive (0,k) (by constructor <;> omega)
      change 1 ≤ x k-x 0 at h
      grind_linarith
  · by_cases eq : k = 7
    · simpa [eq] using short
    · have h := s.positive (k,7) (by constructor <;> omega)
      change 1 ≤ x 7-x k at h
      grind_linarith

/-- A short optimal face is a singleton. Taking one fortieth of the way from
    one minimizer to another moves every mark by strictly less than one. -/
theorem unique_of_book (book : bookComplete) (l : List Edge) (hl : legal l)
    (x y : Nat → F) (x0 : x 0=0) (y0 : y 0=0)
    (hx : inOrder l.toArray x) (hy : inOrder l.toArray y)
    (best : shortestFor l.toArray x) (length_eq : y 7 = x 7) (short : x 7 < 40) :
    ∀ k < 8, x k = y k := by
  let w := fun i => (39*x i + y i)/40
  have nz : (40 : F) ≠ 0 := by grind_linarith
  have mix (i : Nat) : w i*40 = 39*x i+y i := Field.div_mul_cancel nz
  clear_value w
  have w0 : w 0 = 0 := by have h := mix 0; grind_linarith
  have w7 : w 7 = x 7 := by have h := mix 7; grind_linarith
  have edgeMix (e : Edge) : ed w e*40 = 39*ed x e+ed y e := by
    have a := mix e.1
    have b := mix e.2
    unfold ed; grind_linarith
  have hw : inOrder l.toArray w := by
    intro i hi
    have a := hx i hi
    have b := hy i hi
    have p := edgeMix (indexEdge l.toArray i)
    have q := edgeMix (indexEdge l.toArray (i-1))
    by_cases eq : i=0 <;> simp only [eq, ↓reduceIte] at * <;> grind_linarith
  have sx := separated_of_order _ hl _ hx
  have sy := separated_of_order _ hl _ hy
  have sw := separated_of_order _ hl _ hw
  have xi := shortIntegralMarks book x sx x0 short (best_in_chamber hl hx best)
  have wi := shortIntegralMarks book w sw w0 (w7 ▸ short)
    (best_in_chamber hl hw (fun v h0 hv => w7 ▸ best v h0 hv))
  intro k hk
  obtain ⟨a, ha⟩ := xi k hk
  obtain ⟨b, hb⟩ := wi k hk
  have xb := mark_bounds sx x0 short k hk
  have yb := mark_bounds sy y0 (length_eq ▸ short) k hk
  have h := mix k
  have small₁ : (a : F) < (b+1 : Int) := by rw [Ring.intCast_add, Ring.intCast_one]; grind_linarith
  have small₂ : (b : F) < (a+1 : Int) := by rw [Ring.intCast_add, Ring.intCast_one]; grind_linarith
  have below₁ := OrderedRing.lt_of_intCast_lt_intCast _ _ small₁
  have below₂ := OrderedRing.lt_of_intCast_lt_intCast _ _ small₂
  have same : a = b := by omega
  rw [← same, ← ha] at hb
  grind_linarith

end EightMark
