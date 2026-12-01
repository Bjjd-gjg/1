import CoverageBridge

namespace RulerCover
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- At any positive cap, every chamber realized below the cap also has a
    representative exactly at the cap. This works for every number of marks. -/
theorem exists_at_cap (n last : Nat) (x : Nat → F) (B : F) (s : Separated n x)
    (zero : x 0=0) (positive : 0 < x last) (below : x last ≤ B) :
    ∃ y : Nat → F, y 0=0 ∧ y last=B ∧ Separated n y ∧
      ∀ p q : Edge, distance x p < distance x q ↔ distance y p < distance y q := by
  let c := B / x last
  have nz : x last ≠ 0 := by grind
  have prod : c*x last = B := Field.div_mul_cancel nz
  clear_value c
  have large : 1 ≤ c := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right positive).mp
    rw [prod]; grind
  have hc : 0 < c := by grind_linarith
  let y := fun i => c*x i
  have scale (p : Edge) : distance y p = c*distance x p := by dsimp [y, distance]; grind
  have step (p q : Edge) (hpq : distance x p+1 ≤ distance x q) :
      distance y p+1 ≤ distance y q := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left hpq (Std.le_of_lt hc)
    rw [scale,scale]
    grind
  refine ⟨y, by dsimp [y]; rw [zero]; grind, prod, ⟨?_,?_⟩, ?_⟩
  · intro p hp
    have h := OrderedRing.mul_le_mul_of_nonneg_left (s.positive p hp) (Std.le_of_lt hc)
    rw [scale]; grind
  · intro p q hp hq ne
    exact (s.apart p q hp hq ne).imp (step p q) (step q p)
  · intro p q
    rw [scale,scale]
    constructor
    · exact fun h => OrderedRing.mul_lt_mul_of_pos_left h hc
    · intro h
      apply Classical.byContradiction
      intro ne
      have back : distance x q ≤ distance x p := by grind
      have rev := OrderedRing.mul_le_mul_of_nonneg_left back (Std.le_of_lt hc)
      grind

#check exists_at_cap
#print axioms exists_at_cap
end RulerCover
