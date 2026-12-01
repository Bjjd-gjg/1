import FinalNative
import ShortFace

namespace EightMark
open Std Lean.Grind

/-- The minimum length of a nonintegral chamber-optimal vertex is exactly 40. -/
theorem F8_eq_40 {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] :
    attainable (40 : F) ∧ ∀ t : F, attainable t → 40 ≤ t :=
  sharp_field_of_book (complete_of_covers fullBook allLeaves)

#check F8_eq_40
#print axioms F8_eq_40

/-- Every short chamber minimizer agrees in all eight marks with every
    other feasible ruler of the same length in the same chamber. -/
theorem short_face_unique {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] (l : List RulerCover.Edge) (hl : legal l)
    (x y : Nat → F) (x0 : x 0=0) (y0 : y 0=0)
    (hx : RulerLP.inOrder l.toArray x) (hy : RulerLP.inOrder l.toArray y)
    (best : RulerLP.shortestFor l.toArray x) (length_eq : y 7 = x 7) (short : x 7 < 40) :
    ∀ k < 8, x k = y k :=
  unique_of_book (complete_of_covers fullBook allLeaves) l hl x y x0 y0 hx hy best length_eq short

#check short_face_unique
#print axioms short_face_unique
end EightMark
