import Threshold

namespace EightMark
open Std Lean.Grind RulerCover RulerLP
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem index_at (l : List Edge) (i : Nat) (hi : i < l.length) :
    indexEdge l.toArray i = l[i] := by simp [indexEdge, hi]

private theorem order_strict (l : List Edge) (ok : legal l) (x : Nat → R)
    (h : inOrder l.toArray x) : l.Pairwise (fun p q => ed x p < ed x q) := by
  have n : l.length = 28 := ok.length_eq.trans (by decide)
  let u := fun k => ed x (indexEdge l.toArray k)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hh := RulerRounding.chain_span u i (j-i) (by
    intro v hv
    have hk : i+v+1 < 28 := by omega
    have row := h (i+v+1) hk
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at row
    change u (i+v)+1 ≤ u (i+v+1)
    dsimp [u]; grind_linarith)
  have pos := OrderedRing.pos_natCast_of_pos (R := R) (j-i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at hh
  simp only [u, index_at l i hi, index_at l j hj] at hh
  grind_linarith

theorem separated_of_order (l : List Edge) (ok : legal l) (x : Nat → R)
    (h : inOrder l.toArray x) : Separated 8 x := by
  have n : l.length = 28 := ok.length_eq.trans (by decide)
  let u := fun k => ed x (indexEdge l.toArray k)
  have gap (i j : Nat) (lt : i < j) (hj : j < 28) : u i+1 ≤ u j := by
    have step := RulerRounding.chain_span u i (j-i) (by
      intro v hv
      have row := h (i+v+1) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at row
      dsimp [u]; grind_linarith)
    rw [Nat.add_sub_of_le (by omega : i ≤ j)] at step
    have hn := OrderedRing.natCast_le_natCast_of_le (R := R) 1 (j-i) (by omega)
    rw [Semiring.natCast_one] at hn
    grind_linarith
  have pos : 1 ≤ u 0 := by
    have a := h 0 (by decide)
    dsimp [inOrder] at a; change (1 : R) ≤ ed x (indexEdge l.toArray 0)-0 at a
    dsimp [u]; grind_linarith
  have find (p : Edge) (hp : edgeOK 8 p) : ∃ i, i < 28 ∧ indexEdge l.toArray i = p := by
    have mem : p ∈ labels 8 := by
      obtain ⟨i,j⟩ := p
      simp [edgeOK, labels] at *; omega
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (ok.mem_iff.mpr mem)
    exact ⟨i, by omega, (index_at l i hi).trans eq⟩
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := find p hp
    change 1 ≤ u i
    by_cases eq : i=0
    · simpa [eq] using pos
    · have gg := gap 0 i (by omega) hi; grind_linarith
  · intro p q hp hq ne
    obtain ⟨i,hi,rfl⟩ := find p hp
    obtain ⟨j,hj,rfl⟩ := find q hq
    change u i+1 ≤ u j ∨ u j+1 ≤ u i
    by_cases lt : i < j
    · exact Or.inl (gap i j lt hj)
    · have diff : i ≠ j := fun e => ne (by rw [e])
      exact Or.inr (gap j i (by omega) hi)

theorem unique_order (x : Nat → R) (l k : List Edge) (hl : legal l) (hk : legal k)
    (a : inOrder l.toArray x) (b : inOrder k.toArray x) : l = k := by
  apply List.Perm.eq_of_pairwise (le := fun p q => ed x p < ed x q)
  · intro p q _ _ pq qp
    grind
  · exact order_strict l hl x a
  · exact order_strict k hk x b
  · exact hl.trans hk.symm

def namedMarks (f : R) (k : Nat) : R := [0,2,3,15,22,26,f,40].getD k 0

theorem witness_order (f : R) (half : 2*f=63) :
    inOrder Threshold40.pairs.toArray (namedMarks f) := by
  intro i hi
  have list (j : Fin 28) : 1 ≤ ed (namedMarks f) (indexEdge Threshold40.pairs.toArray j.val) -
      (if j.val=0 then 0 else ed (namedMarks f) (indexEdge Threshold40.pairs.toArray (j.val-1))) := by
    revert j
    simp +decide [Fin.forall_fin_succ, indexEdge, Threshold40.pairs, ed, namedMarks, List.getD]
    repeat' apply And.intro
    all_goals grind_linarith
  exact list ⟨i,hi⟩

theorem named_bound (v : Nat → R) (zero : v 0=0) (h : inOrder Threshold40.pairs.toArray v) :
    40 ≤ v 7 ∧ (v 7 ≤ 40 → 2*v 6-v 4-1 ≤ 40 →
      v 1=2 ∧ v 2=3 ∧ v 3=15 ∧ v 4=22 ∧ v 5=26 ∧ 2*v 6=63 ∧ v 7=40) ∧
      40 ≤ 2*v 6-v 4-1 := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 3 (by decide)
  have d := h 9 (by decide)
  have e := h 11 (by decide)
  have f := h 15 (by decide)
  have k := h 7 (by decide)
  dsimp [indexEdge, Threshold40.pairs, ed] at a b c d e f k
  rw [zero] at b c
  constructor
  · grind_linarith
  constructor
  · intro _ _
    repeat' apply And.intro
    all_goals grind_linarith
  · grind_linarith

theorem witness_shortest (f : R) (half : 2*f=63) : shortest (namedMarks f) := by
  intro l ok hf v zero hv
  have legal40 : legal Threshold40.pairs := by unfold legal; decide +kernel
  have eq := unique_order _ l _ ok legal40 hf (witness_order f half)
  subst l
  exact (named_bound v zero hv).1

theorem half_not_integer (f : R) (half : 2*f=63) : ¬ ∃ z : Int, f=(z:R) := by
  rintro ⟨z,rfl⟩
  have eq : (((2*z : Int) : R)) = ((63 : Int) : R) := by
    rw [Ring.intCast_mul]; grind
  have le : 2*z ≤ 63 := OrderedRing.le_of_intCast_le_intCast _ _ (Std.le_of_eq eq)
  have ge : 63 ≤ 2*z := OrderedRing.le_of_intCast_le_intCast _ _ (Std.le_of_eq eq.symm)
  omega

/-- In a real convex chamber, a point is extreme iff it is never the midpoint
    of two distinct points. Only the eight represented marks are compared. -/
def vertexIn (l : List Edge) (x : Nat → R) : Prop :=
  ∀ u v : Nat → R, u 0=0 → v 0=0 → inOrder l.toArray u → inOrder l.toArray v →
    (∀ i < 8, u i+v i=x i+x i) → ∀ i < 8, u i=v i

theorem witness_vertex (f : R) (hf : 2*f=63) : vertexIn Threshold40.pairs (namedMarks f) := by
  intro u v u0 v0 hu hv mid
  obtain ⟨ul,ui,ue⟩ := named_bound u u0 hu
  obtain ⟨vl,vi,ve⟩ := named_bound v v0 hv
  have m4 := mid 4 (by decide)
  have m6 := mid 6 (by decide)
  have m7 := mid 7 (by decide)
  change u 4+v 4=22+22 at m4
  change u 6+v 6=f+f at m6
  change u 7+v 7=40+40 at m7
  obtain ⟨u1,u2,u3,u4,u5,u6,u7⟩ := ui (by grind_linarith) (by grind_linarith)
  obtain ⟨v1,v2,v3,v4,v5,v6,v7⟩ := vi (by grind_linarith) (by grind_linarith)
  have all : ∀ k : Fin 8, u k = v k := by
    simp [Fin.forall_fin_succ]; repeat' apply And.intro <;> grind_linarith
  exact fun i hi => all ⟨i,hi⟩

def attainable {R : Type} [CommRing R] [LE R] (t : R) : Prop :=
  ∃ x : Nat → R, ∃ l : List Edge, x 0=0 ∧ x 7=t ∧ legal l ∧ inOrder l.toArray x ∧
    Separated 8 x ∧ shortest x ∧ vertexIn l x ∧ ∃ k < 8, ¬ ∃ a : Int, x k=(a:R)

theorem forty_attainable (f : R) (half : 2*f=63) : attainable (40 : R) := by
  have leg : legal Threshold40.pairs := by unfold legal; decide +kernel
  have h := witness_order f half
  exact ⟨namedMarks f, Threshold40.pairs, rfl, rfl, leg, h, separated_of_order _ leg _ h,
    witness_shortest f half, witness_vertex f half, 6, by decide, half_not_integer f half⟩

theorem sharp_of_book (book : bookComplete) (f : R) (half : 2*f=63) :
    attainable (40 : R) ∧ ∀ t : R, attainable t → 40 ≤ t := by
  refine ⟨forty_attainable f half, ?_⟩
  intro t h
  obtain ⟨x,_,h0,len,_,_,s,best,_,k,hk,frac⟩ := h
  apply Classical.byContradiction
  intro small
  have hs : x 7 < 40 := by grind
  exact frac (shortIntegralMarks book x s h0 hs best k hk)

theorem sharp_field_of_book {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] (book : bookComplete) :
    attainable (40 : F) ∧ ∀ t : F, attainable t → 40 ≤ t := by
  apply sharp_of_book book ((63 : F)/2)
  have nz : (2 : F) ≠ 0 := by grind_linarith
  have h := Field.div_mul_cancel (x := (63 : F)) nz
  grind

end EightMark
