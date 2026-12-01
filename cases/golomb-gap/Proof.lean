import Std

namespace Golomb8

def marks2 : List Int := [0, 8, 14, 43, 54, 70, 74, 92]

def differences : List Int → List Int
  | [] => []
  | x :: xs => xs.map (fun y => y-x) ++ differences xs

-- At scale two, each positive distance and each separation is at least two.
theorem witness_valid :
    let ds := differences marks2
    ds.length = 28 ∧ (∀ a ∈ ds, 2 ≤ a) ∧ ds.Nodup ∧
    (∀ a ∈ ds, ∀ b ∈ ds, a < b → a + 2 ≤ b) := by decide

open Std Lean.Grind

section
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- Coordinates 0,a,b,c,d,e,f,z. Each hypothesis compares two distances
-- consecutive in the order at the witness. This relaxation is already sharp.
theorem certificate (a b c d e f z : R)
    (h1 : (f-e)+1 ≤ b-a)
    (h2 : (b-a)+1 ≤ a)
    (h3 : b+1 ≤ e-d)
    (h4 : (e-d)+1 ≤ z-f)
    (h5 : (e-c)+1 ≤ c-b)
    (h6 : (c-b)+1 ≤ f-c)
    (h7 : (z-d)+1 ≤ d-b) :
    46 ≤ z ∧ (z ≤ 46 → a = 4 ∧ b = 7 ∧ 2*c = 43 ∧ d = 27 ∧ e = 35 ∧ f = 37 ∧ z = 46) := by
  constructor
  · grind_linarith
  · intro bound
    repeat' apply And.intro
    all_goals grind_linarith
end

-- List.Pairwise expresses all the separated comparisons, not just adjacent ones.
def orderedDistances {R : Type} [Sub R] (a b c d e f z : R) : List R :=
  [f-e, b-a, a, d-c, b, e-d, z-f, f-d, z-e, e-c, c-b, f-c, c-a, z-d,
   d-b, c, d-a, z-c, d, e-b, f-b, e-a, f-a, e, f, z-b, z-a, z]

def chamber {R : Type} [CommRing R] [LE R] (a b c d e f z : R) : Prop :=
  1 ≤ f-e ∧ (orderedDistances a b c d e f z).Pairwise (fun u v => u+1 ≤ v)

theorem witness_in_chamber :
    chamber (4 : Rat) 7 (43/2) 27 35 37 46 := by
  unfold chamber orderedDistances
  decide +kernel

theorem chamber_rigidity {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (a b c d e f z : R) (h : chamber a b c d e f z) :
    46 ≤ z ∧ (z ≤ 46 → a = 4 ∧ b = 7 ∧ 2*c = 43 ∧ d = 27 ∧ e = 35 ∧ f = 37 ∧ z = 46) := by
  have step (i : Fin 27) :
      let V := orderedDistances a b c d e f z
      V[i.val]'(by change i.val < 28; omega) + 1 ≤
        V[i.val+1]'(by change i.val+1 < 28; omega) := by
    apply (List.pairwise_iff_getElem.mp h.2)
    omega
  exact certificate a b c d e f z (step 0) (step 1) (step 4) (step 5)
    (step 9) (step 10) (step 13)
end Golomb8

namespace Threshold40
open Std Lean.Grind

def distances {R : Type} [Sub R] (a b c d e f z : R) : List R :=
  [b-a, a, b, e-d, f-e, d-c, z-f, f-d, e-c, c-b, c-a, z-e, c, f-c,
   z-d, d-b, d-a, d, e-b, e-a, z-c, e, f-b, f-a, f, z-b, z-a, z]

def pairs : List (Nat × Nat) :=
  [(1,2),(0,1),(0,2),(4,5),(5,6),(3,4),(6,7),(4,6),(3,5),(2,3),(1,3),
   (5,7),(0,3),(3,6),(4,7),(2,4),(1,4),(0,4),(2,5),(1,5),(3,7),(0,5),
   (2,6),(1,6),(0,6),(2,7),(1,7),(0,7)]

theorem all_pairs : pairs.Perm ((List.range 8).flatMap (fun j =>
    (List.range j).map (fun i => (i,j)))) := by decide +kernel

theorem pair_values {R : Type} [CommRing R] (a b c d e f z : R) :
    let x := [0,a,b,c,d,e,f,z]
    pairs.map (fun p => x.getD p.2 0 - x.getD p.1 0) = distances a b c d e f z := by
  have sub0 (y : R) : y-0 = y := by grind
  dsimp [pairs, List.getD, distances]
  simp [sub0]

def chamber {R : Type} [CommRing R] [LE R] (a b c d e f z : R) : Prop :=
  1 ≤ b-a ∧ (distances a b c d e f z).Pairwise (fun u v => u+1 ≤ v)

theorem witness_in_chamber : chamber (2 : Rat) 3 15 22 26 (63/2) 40 := by
  unfold chamber distances
  decide +kernel

/-- The objective minimizes at 40 on the whole chamber. On the supporting
    face f-d = z-f+1 the remaining contact equations isolate a single point. -/
theorem supporting_faces {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (a b c d e f z : R) (h : chamber a b c d e f z) :
    40 ≤ z ∧ (z ≤ 40 → (z-f)+1 = f-d →
      a = 2 ∧ b = 3 ∧ c = 15 ∧ d = 22 ∧ e = 26 ∧ 2*f = 63 ∧ z = 40) := by
  have step (i : Fin 27) :
      let V := distances a b c d e f z
      V[i.val]'(by change i.val < 28; omega) + 1 ≤
        V[i.val+1]'(by change i.val+1 < 28; omega) := by
    apply (List.pairwise_iff_getElem.mp h.2)
    omega
  have h0 := h.1
  have h1 : b-a+1 ≤ a := step 0
  have h3 : b+1 ≤ e-d := step 2
  have h9 : e-c+1 ≤ c-b := step 8
  have h11 : c-a+1 ≤ z-e := step 10
  have h15 : z-d+1 ≤ d-b := step 14
  constructor
  · grind_linarith
  · intro hz hf
    repeat' apply And.intro
    all_goals grind_linarith

theorem contact_bound {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (a b c d e f z : R) (h : chamber a b c d e f z) : (z-f)+1 ≤ f-d := by
  exact List.pairwise_iff_getElem.mp h.2 (i := 6) (j := 7)
    (by change 6 < 28; decide) (by change 7 < 28; decide) (by decide)

/-- An affine functional exposes the fractional endpoint, even though
    the length alone need not expose it. -/
theorem exposes {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (a b c d e f z : R) (h : chamber a b c d e f z) :
    40 ≤ 2*f-d-1 ∧ (2*f-d-1 ≤ 40 →
      a = 2 ∧ b = 3 ∧ c = 15 ∧ d = 22 ∧ e = 26 ∧ 2*f = 63 ∧ z = 40) := by
  obtain ⟨lower, isolate⟩ := supporting_faces a b c d e f z h
  have contact := contact_bound a b c d e f z h
  constructor
  · grind_linarith
  · intro bound
    apply isolate <;> grind_linarith

/-- Every shortest ruler in this chamber lies on the segment obtained by
    moving just the seventh mark; the two ends are half-integral and integral. -/
theorem optimal_segment {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (a b c d e f : R) :
    chamber a b c d e f 40 ↔
    a = 2 ∧ b = 3 ∧ c = 15 ∧ d = 22 ∧ e = 26 ∧ 63 ≤ 2*f ∧ f ≤ 32 := by
  constructor
  · intro h
    have step (i : Fin 27) :
        let V := distances a b c d e f (40 : R)
        V[i.val]'(by change i.val < 28; omega) + 1 ≤
          V[i.val+1]'(by change i.val+1 < 28; omega) := by
      apply (List.pairwise_iff_getElem.mp h.2)
      omega
    have h0 := h.1
    have h1 : b-a+1 ≤ a := step 0
    have h3 : b+1 ≤ e-d := step 2
    have h5 : f-e+1 ≤ d-c := step 4
    have h7 := contact_bound a b c d e f 40 h
    have h9 : e-c+1 ≤ c-b := step 8
    have h11 : c-a+1 ≤ 40-e := step 10
    have h15 : 40-d+1 ≤ d-b := step 14
    repeat' apply And.intro
    all_goals grind_linarith
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, lo, hi⟩
    simp [chamber, distances, List.pairwise_cons]
    repeat' apply And.intro
    all_goals grind_linarith

end Threshold40

namespace RulerRounding
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The defining interval of a floored doubled mark, written without requiring
    a specific floor-ring library. Applied at four indices, this lemma
    preserves each comparison in any finite ruler. -/
def floorCell (x q : R) : Prop := q ≤ 2*x ∧ 2*x < q+1

theorem preserves_order (a b c d A B C D : R)
    (ha : floorCell a A) (hb : floorCell b B)
    (hc : floorCell c C) (hd : floorCell d D) (sep : b-a+1 ≤ d-c) :
    B-A < D-C := by
  unfold floorCell at *
  grind_linarith

theorem preserves_positive (a b A B : R)
    (ha : floorCell a A) (hb : floorCell b B) (sep : a+1 ≤ b) : A < B := by
  unfold floorCell at *
  grind_linarith

attribute [local instance] Semiring.natCast Ring.intCast

theorem int_mono {v w : Int} (h : v ≤ w) : (v : R) ≤ (w : R) := by
  apply Classical.byContradiction
  intro hn
  have ht : (w : R) < (v : R) := by grind
  have := OrderedRing.lt_of_intCast_lt_intCast _ _ ht
  omega

theorem exists_bounded_cell (B : Nat) (x : R) (lo : 0 ≤ 2*x)
    (hi : 2*x < (B : R)) : ∃ q : Nat, q < B ∧ floorCell x (q : R) := by
  induction B with
  | zero => rw [Semiring.natCast_zero] at hi; grind
  | succ B ih =>
    rw [Semiring.natCast_succ] at hi
    by_cases h : 2*x < (B : R)
    · obtain ⟨q,hq,hcell⟩ := ih h
      exact ⟨q, by omega, hcell⟩
    · exact ⟨B, by omega, by unfold floorCell; grind_linarith⟩

theorem segment_packing (a b : R) (A B m : Int)
    (ha : floorCell a (A : R)) (hb : floorCell b (B : R))
    (span : (m : R) ≤ b-a) : 2*m ≤ B-A := by
  apply Classical.byContradiction
  intro hn
  have h : B-A ≤ 2*m-1 := by omega
  have hc := int_mono (R := R) h
  simp [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_one] at hc
  unfold floorCell at *
  grind_linarith

theorem block_packing (a b c d : R) (A B C D m : Int)
    (ha : floorCell a (A : R)) (hb : floorCell b (B : R))
    (hc : floorCell c (C : R)) (hd : floorCell d (D : R))
    (span : (m : R) ≤ (d-c)-(b-a)) : 2*m-1 ≤ (D-C)-(B-A) := by
  apply Classical.byContradiction
  intro hn
  have h : (D-C)-(B-A) ≤ 2*m-2 := by omega
  have hn' := int_mono (R := R) h
  simp [Ring.intCast_sub, Ring.intCast_mul] at hn'
  unfold floorCell at *
  grind_linarith

theorem chain_span (u : Nat → R) (i n : Nat)
    (h : ∀ j < n, u (i+j)+1 ≤ u (i+j+1)) :
    u i+(n : R) ≤ u (i+n) := by
  induction n with
  | zero => simp [Semiring.natCast_zero]; grind_linarith
  | succ n ih =>
    have prev := ih (fun j hj => h j (by omega))
    have last := h n (by omega)
    rw [Semiring.natCast_succ]
    grind_linarith

end RulerRounding
