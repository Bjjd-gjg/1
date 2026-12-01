import LinearCertificates

namespace RulerLP
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

def gap (x : Nat → R) (i : Nat) := x (i+1)-x i
def mark (g : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => mark g n + g n

theorem sum_interval (g : Nat → R) (i j : Nat) (h : i ≤ j) (n : Nat) :
    lin (interval (i,j)) g n = mark g (min n j)-mark g (min n i) := by
  induction n with
  | zero => simp [mark, lin]; grind
  | succ n ih =>
    by_cases low : n < i
    · have hj : n+1 ≤ j := by omega
      have hi : n+1 ≤ i := by omega
      simp [lin, ih, interval, show ¬i≤n by omega, Nat.min_eq_left hj, Nat.min_eq_left hi,
        Nat.min_eq_left (by omega : n ≤ j), Nat.min_eq_left (by omega : n ≤ i),
        Ring.intCast_zero]; grind
    · by_cases high : j ≤ n
      · have hi : i ≤ n := by omega
        simp [lin, ih, interval, show ¬n<j by omega, Nat.min_eq_right hi,
          Nat.min_eq_right high, Nat.min_eq_right (by omega : j ≤ n+1),
          Nat.min_eq_right (by omega : i ≤ n+1), Ring.intCast_zero]; grind
      · have hi : i ≤ n := by omega
        have hj : n+1 ≤ j := by omega
        simp [lin, ih, interval, hi, show n<j by omega, Nat.min_eq_right hi,
          Nat.min_eq_right (by omega : i ≤ n+1), Nat.min_eq_left hj,
          Nat.min_eq_left (by omega : n ≤ j), Ring.intCast_one, mark]; grind

theorem mark_gap (x : Nat → R) (n : Nat) : mark (gap x) n = x n-x 0 := by
  induction n with
  | zero => simp [mark]; grind
  | succ n ih => simp [mark, gap, ih]; grind

theorem length_eq_mark (g : Nat → R) : length g = mark g 7 := by
  have aux (n : Nat) : lin (fun _ => 1) g n = mark g n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [lin, ih, mark, Ring.intCast_one]; grind
  exact aux 7

private theorem lin_sub (a b : Coeff) (g : Nat → R) (n : Nat) :
    lin (fun k => a k-b k) g n = lin a g n-lin b g n := by
  induction n with
  | zero => simp [lin]; grind
  | succ n ih => simp [lin, ih, Ring.intCast_sub]; grind

def ed (x : Nat → R) (e : Nat × Nat) := x e.2-x e.1
def indexEdge (o : Order) (i : Nat) := o[i]?.getD (0,0)
def inOrder [LE R] (o : Order) (x : Nat → R) : Prop :=
  ∀ i < 28, 1 ≤ ed x (indexEdge o i) -
    (if i=0 then 0 else ed x (indexEdge o (i-1)))

theorem marked_row (o : Order) (valid : ∀ i < 28,
    (indexEdge o i).1 ≤ (indexEdge o i).2 ∧ (indexEdge o i).2 ≤ 7)
    (g : Nat → R) (i : Nat) (hi : i < 28) :
    lin (row o i) g 7 = ed (mark g) (indexEdge o i) -
      (if i=0 then 0 else ed (mark g) (indexEdge o (i-1))) := by
  have val (j : Nat) (hj : j < 28) :
      lin (interval (indexEdge o j)) g 7 = ed (mark g) (indexEdge o j) := by
    obtain ⟨a,b⟩ := valid j hj
    simpa [ed, Nat.min_eq_right b, Nat.min_eq_right (Nat.le_trans a b)] using
      sum_interval g (indexEdge o j).1 (indexEdge o j).2 a 7
  have first : i ≠ 28 := by omega
  change lin (fun k => row o i k) g 7 = _
  simp only [row, first, ↓reduceIte]
  simp only [indexEdge] at val
  rw [lin_sub, val i hi]
  by_cases e : i=0
  · simp [e, lin_zero, indexEdge]
  · simp only [e, ↓reduceIte]
    rw [val (i-1) (by omega)]
    rfl

theorem feasible_iff [LE R] (o : Order) (valid : ∀ i < 28,
    (indexEdge o i).1 ≤ (indexEdge o i).2 ∧ (indexEdge o i).2 ≤ 7) (g : Nat → R) :
    feasible o g ↔ inOrder o (mark g) := by
  unfold feasible inOrder
  constructor <;> intro h i hi
  · rw [← marked_row o valid g i hi]; exact h i hi
  · rw [marked_row o valid g i hi]; exact h i hi

end RulerLP

namespace RulerLP
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def shortestFor (o : Order) (x : Nat → R) : Prop :=
  ∀ v : Nat → R, v 0 = 0 → inOrder o v → x 7 ≤ v 7

/-- Translate a certified gap verdict into integrality of the physical marks
    for every shortest ruler in this distance order. -/
theorem short_marks (o : Order) (cert : shortIntegral o)
    (valid : ∀ i < 28, (indexEdge o i).1 ≤ (indexEdge o i).2 ∧ (indexEdge o i).2 ≤ 7)
    (x : Nat → R) (h0 : x 0 = 0) (ordered : inOrder o x) (short : x 7 < 40)
    (best : shortestFor o x) : ∀ j < 8, ∃ z : Int, x j = (z : R) := by
  have recov : mark (gap x) = x := by
    funext j; rw [mark_gap, h0]; grind
  have feas := (feasible_iff o valid (gap x)).mpr (by rwa [recov])
  have len : length (gap x) = x 7 := by rw [length_eq_mark, recov]
  have opt (w : Nat → R) (hw : feasible o w) : length (gap x) ≤ length w := by
    rw [len, length_eq_mark]
    exact best (mark w) rfl ((feasible_iff o valid w).mp hw)
  have gs := cert (gap x) feas (by rwa [len]) opt
  intro j hj
  induction j with
  | zero => exact ⟨0, by rw [h0, Ring.intCast_zero]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := gs k (by omega)
    change x (k+1)-x k = (b : R) at hb
    refine ⟨a+b, ?_⟩
    rw [Ring.intCast_add]
    grind_linarith

end RulerLP
