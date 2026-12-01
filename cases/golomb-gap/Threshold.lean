import CoverageBridge
import GapCoordinates

namespace EightMark
open Std Lean.Grind RulerLP RulerCover
attribute [local instance] Semiring.natCast Ring.intCast

def legal (l : List Edge) := l.Perm (labels 8)

def shortest {R : Type} [CommRing R] [LE R] (x : Nat → R) : Prop :=
  ∀ l : List Edge, legal l → inOrder l.toArray x → shortestFor l.toArray x

private def rev (e : Edge) : Edge := (7-e.2,7-e.1)

private theorem eligible (l : List Edge) (ok : legal l) (p : Edge) (hp : p ∈ l) :
    edgeOK 8 p := by
  have h := ok.mem_iff.mp hp
  obtain ⟨i,j⟩ := p
  simp [labels] at h
  exact ⟨h.2.2, h.2.1⟩

private theorem size28 (l : List Edge) (h : legal l) : l.length = 28 := by
  exact h.length_eq.trans (by decide)

private theorem idx (l : List Edge) (h : legal l) (i : Nat) (hi : i < 28) :
    indexEdge l.toArray i = l[i]'(by rw [size28 l h]; exact hi) := by
  have hh : i < l.length := by rwa [size28 l h]
  simp [indexEdge, hh]

private theorem rev_legal {l : List Edge} (ok : legal l) : legal (l.map rev) := by
  apply (ok.map rev).trans
  decide +kernel

private theorem mem_order (m : List Nat) (hm : m.length = 8) : legal (order m) := by
  unfold legal order
  rw [hm]
  apply List.mergeSort_perm

section
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem fits {x : Nat → R} (s : Separated 8 x) (l : List Edge) (ok : legal l)
    (ord : l.Pairwise (fun p q => distance x p+1 ≤ distance x q)) : inOrder l.toArray x := by
  intro i hi
  rw [idx l ok i hi]
  by_cases eq : i=0
  · subst i
    have hlen : 0 < l.length := by rw [size28 l ok]; decide
    have h := s.positive l[0] (eligible l ok _ (List.getElem_mem hlen))
    unfold distance at h
    simp [ed]; grind_linarith
  · have prev : i-1 < l.length := by rw [size28 l ok]; omega
    have curr : i < l.length := by rwa [size28 l ok]
    have pair := List.pairwise_iff_getElem.mp ord (i-1) i prev curr (by omega)
    rw [idx l ok (i-1) (by omega)]
    simp only [eq, ↓reduceIte]
    change ed x l[i-1]+1 ≤ ed x l[i] at pair
    grind_linarith

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem mirrorFits {x : Nat → R} (l : List Edge) (ok : legal l) :
    inOrder l.toArray (mirror x) ↔ inOrder (l.map rev).toArray x := by
  have val (i : Nat) (hi : i < 28) :
      ed (mirror x) (indexEdge l.toArray i) = ed x (indexEdge (l.map rev).toArray i) := by
    rw [idx l ok i hi, idx _ (rev_legal ok) i hi, List.getElem_map]
    unfold ed mirror rev; grind
  unfold inOrder
  constructor <;> intro h i hi <;> specialize h i hi
  · rwa [val i hi, val (i-1) (by omega)] at h
  · rwa [val i hi, val (i-1) (by omega)]

private theorem mirrorShortest {x : Nat → R} (h0 : x 0=0) (best : shortest x) :
    shortest (mirror x) := by
  intro l ok ord v v0 hv
  have trueOrder := (mirrorFits l ok).mp ord
  have same : (l.map rev).map rev = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map]
      have h := eligible l ok l[i] (List.getElem_mem hj)
      simp only [edgeOK] at h
      simp only [rev, Prod.ext_iff]
      omega
  have hv' : inOrder (l.map rev).toArray (mirror v) := by
    apply (mirrorFits (l.map rev) (rev_legal ok)).mpr
    rwa [same]
  have z0 : mirror v 0=0 := by simp [mirror]; grind
  have h := best _ (rev_legal ok) trueOrder (mirror v) z0 hv'
  simp [mirror, h0, v0] at *; grind_linarith

def bookComplete : Prop := ∀ m ∈ search [0] 7, shortIntegral (order m).toArray

/-- The sole finite premise concerns entries in the executable search.
    All geometric and optimality hypotheses are about the original marks. -/
theorem shortIntegralMarks (book : bookComplete) (x : Nat → R) (s : Separated 8 x)
    (h0 : x 0=0) (hs : x 7 < 40) (best : shortest x) :
    ∀ j < 8, ∃ a : Int, x j = (a : R) := by
  obtain ⟨z,hor,m,hm,hlen,ord⟩ := short_covered x s h0 hs
  let l := order m
  have ok : legal l := mem_order m hlen
  have bounds (i : Nat) (hi : i < 28) : (indexEdge l.toArray i).1 ≤ (indexEdge l.toArray i).2 ∧
      (indexEdge l.toArray i).2 ≤ 7 := by
    rw [idx l ok i hi]
    have hidx : i < l.length := by rwa [size28 l ok]
    have h := eligible l ok l[i] (List.getElem_mem hidx)
    unfold edgeOK at h
    omega
  have applyCert (v : Nat → R) (sv : Separated 8 v) (zero : v 0=0) (below : v 7<40)
      (opt : shortest v) (inL : l.Pairwise (fun p q => distance v p+1 ≤ distance v q)) :
      ∀ j < 8, ∃ a : Int, v j = (a : R) := by
    have ho := fits sv l ok inL
    exact short_marks _ (book m hm) bounds v zero ho below (opt l ok ho)
  rcases hor with eq|eq
  · rw [eq] at ord
    exact applyCert x s h0 hs best ord
  · rw [eq] at ord
    have zero : mirror x 0=0 := by simp [mirror]; grind
    have below : mirror x 7<40 := by simp [mirror,h0]; grind_linarith
    have all := applyCert _ (mirror_separated x s) zero below (mirrorShortest h0 best) ord
    intro j hj
    obtain ⟨a,ha⟩ := all 7 (by decide)
    obtain ⟨b,hb⟩ := all (7-j) (by omega)
    replace ha : x 7-x 0=(a:R) := ha
    change x 7-x (7-(7-j))=(b:R) at hb
    rw [show 7-(7-j)=j by omega] at hb
    exact ⟨a-b, by rw [Ring.intCast_sub]; grind_linarith⟩

end
end EightMark
