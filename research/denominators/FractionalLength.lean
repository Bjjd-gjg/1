import Std

namespace FractionalLength
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
abbrev Edge := Nat × Nat
def dist {R} [Sub R] (x : Nat → R) (e : Edge) := x e.2 - x e.1
def fan (k j : Nat) : List Edge := ((List.range (k+1)).reverse.map (fun i => (i,j)))
def edges : Nat → List Edge
  | 0 => []
  | k+1 => edges k ++ fan k (k+1)

/-- Doubled physical coordinates. A unit of real separation has size two here. -/
def fits {R} [CommRing R] [LE R] (es : List Edge) (x : Nat → R) : Prop :=
  x 0 = 0 ∧ (∀ e ∈ es, 2 ≤ dist x e) ∧ es.Pairwise (fun a b => dist x a + 2 ≤ dist x b)

private theorem memFan (k j : Nat) (e : Edge) : e ∈ fan k j ↔ e.1 ≤ k ∧ e.2 = j := by
  obtain ⟨i,h⟩ := e
  simp [fan]; grind

theorem memEdges (k : Nat) (e : Edge) : e ∈ edges k ↔ e.1 < e.2 ∧ e.2 ≤ k := by
  induction k with
  | zero => simp [edges]; omega
  | succ k ih => simp only [edges, List.mem_append, ih, memFan]; omega

def liftOrder (k : Nat) (es : List Edge) : List Edge :=
  es ++ [(k+1,k+2)] ++ fan k (k+1) ++ fan k (k+2)

private theorem liftPerm {k es} (ok : es.Perm (edges k)) : (liftOrder k es).Perm (edges (k+2)) := by
  have f : fan (k+1) (k+2) = (k+1,k+2)::fan k (k+2) := by
    simp [fan, List.range_succ, List.reverse_append]
  unfold liftOrder
  rw [show edges (k+2) = (edges k ++ fan k (k+1)) ++ fan (k+1) (k+2) by rfl, f]
  simp only [List.append_assoc, List.singleton_append]
  apply List.Perm.append ok
  exact List.perm_middle.symm

def lift (k : Nat) (p : Nat → Int) (i : Nat) : Int :=
  if i ≤ k then p i else if i = k+1 then 2*p k+4 else 3*p k+6

private theorem fanOrdered (k j : Nat) (x : Nat → Int)
    (inc : ∀ i h, i<h → h≤k → x i+2 ≤ x h) :
    (fan k j).Pairwise (fun a b => dist x a+2 ≤ dist x b) := by
  induction k with
  | zero => simp [fan]
  | succ k ih =>
    rw [show fan (k+1) j = (k+1,j)::fan k j by simp [fan,List.range_succ,List.reverse_append]]
    apply List.pairwise_cons.mpr
    constructor
    · intro e he
      obtain ⟨le,eq⟩ := (memFan _ _ _).mp he
      have h := inc e.1 (k+1) (by omega) (by omega)
      simp [dist,eq]; omega
    · exact ih (fun i h lt le => inc i h lt (by omega))

private theorem feasibleLift {k es p} (hk : 0<k) (perm : es.Perm (edges k)) (ok : fits es p) :
    fits (liftOrder k es) (lift k p) := by
  obtain ⟨zero,pos,pairs⟩ := ok
  let x := lift k p
  have old (i) (hi : i≤k) : x i = p i := by simp [x,lift,hi]
  have z : x (k+1)=2*p k+4 := by simp [x,lift,show ¬k+1≤k by omega]
  have w : x (k+2)=3*p k+6 := by simp [x,lift,show ¬k+2≤k by omega]
  have inc (i h : Nat) (lt : i<h) (le : h≤k) : p i+2≤p h := by
    have a := pos (i,h) (perm.mem_iff.mpr ((memEdges _ _).mpr ⟨lt,le⟩))
    simp [dist] at a; omega
  have bound (i) (hi : i≤k) : 0≤p i ∧ p i≤p k := by
    constructor
    · by_cases h : i=0
      · simp [h,zero]
      · have := inc 0 i (by omega) hi; omega
    · by_cases h : i=k
      · simp [h]
      · have := inc i k (by omega) (by omega); omega
  have oldDist (e) (he : e∈es) : dist x e = dist p e ∧ dist p e≤p k := by
    obtain ⟨lt,le⟩ := (memEdges _ _).mp (perm.mem_iff.mp he)
    have a := bound e.1 (by omega)
    have b := bound e.2 le
    simp [dist,old _ le,old _ (by omega : e.1≤k)]; omega
  have within (j) := fanOrdered k j x (fun i h lt le => by
    rw [old _ (by omega), old _ le]; exact inc i h lt le)
  have fa (j e) (he : e∈fan k j) : x j-p k ≤ dist x e ∧ dist x e ≤ x j := by
    obtain ⟨le,eq⟩ := (memFan _ _ _).mp he
    have := bound e.1 le
    simp [dist,eq,old _ le]; omega
  have len := inc 0 k hk (by omega)
  have mid : dist x (k+1,k+2) = p k+2 := by simp [dist,w,z]; omega
  change fits (liftOrder k es) x
  unfold fits liftOrder
  refine ⟨(old 0 (by omega)).trans zero, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((he|rfl)|he)|he
    · rw [(oldDist e he).1]; exact pos e he
    · omega
    · have := fa _ e he; omega
    · have := fa _ e he; omega
  · simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append,
      List.mem_singleton, true_and]
    have pp : es.Pairwise (fun a b => dist x a+2 ≤ dist x b) :=
      pairs.imp_of_mem (fun ha hb h => by rwa [(oldDist _ ha).1,(oldDist _ hb).1])
    refine ⟨⟨⟨pp,?_⟩,within _,?_⟩,within _,?_⟩
    · intro e he f hf
      subst f
      have := oldDist e he
      omega
    · intro e he f hf
      have := fa _ f hf
      rcases he with he|rfl
      · have := oldDist e he; omega
      · omega
    · intro e he f hf
      have := fa _ f hf
      rcases he with (he|rfl)|he
      · have := oldDist e he; omega
      · omega
      · have := fa _ e he; omega

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def leastUnique (k : Nat) (es : List Edge) (p : Nat → Int) : Prop :=
  ∀ x : Nat → R, fits es x → (p k : R) ≤ x k ∧
    (x k ≤ (p k : R) → ∀ i≤k, x i = (p i : R))

theorem liftUnique {k es p} (hk : 0<k) (perm : es.Perm (edges k))
    (best : leastUnique (R:=R) k es p) : leastUnique (R:=R) (k+2) (liftOrder k es) (lift k p) := by
  intro x h
  obtain ⟨zero,pos,pairs⟩ := h
  simp only [liftOrder, List.pairwise_append] at pairs
  have old : fits es x := ⟨zero, fun e he => pos e (by simp [liftOrder,he]), pairs.1.1.1⟩
  have c1 := pairs.1.1.2.2 (0,k) (perm.mem_iff.mpr ((memEdges _ _).mpr ⟨hk,by omega⟩))
    (k+1,k+2) (by simp)
  have c2 := pairs.1.2.2 (k+1,k+2) (by simp)
    (k,k+1) ((memFan _ _ _).mpr ⟨by simp,by simp⟩)
  simp [dist,zero] at c1 c2
  obtain ⟨lower,rigid⟩ := best x old
  have endVal : ((lift k p (k+2) : Int) : R) = 3*(p k : R)+6 := by
    simp [lift]; grind
  rw [endVal]
  constructor
  · grind_linarith
  · intro cap i le
    have eq := rigid (by grind_linarith)
    by_cases hi : i≤k
    · simpa [lift,hi] using eq i hi
    · have hi' : i=k+1 ∨ i=k+2 := by omega
      rcases hi' with rfl|rfl
      · simp [lift]; grind_linarith
      · rw [endVal]; grind_linarith

def existsOdd (R : Type) [CommRing R] [LE R] (k : Nat) :=
  ∃ (es : List Edge) (p : Nat → Int), es.Perm (edges k) ∧ fits es p ∧ p k % 2 = 1 ∧
    leastUnique (R:=R) k es p

theorem step {k} (hk : 0<k) (h : existsOdd R k) : existsOdd R (k+2) := by
  obtain ⟨es,p,perm,ok,odd,uniq⟩ := h
  exact ⟨_,_,liftPerm perm,feasibleLift hk perm ok,by simp [lift]; omega,liftUnique hk perm uniq⟩
end FractionalLength
