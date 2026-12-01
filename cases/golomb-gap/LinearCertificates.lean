import Std

namespace RulerLP
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Coeff := Nat → Int
abbrev Order := Array (Nat × Nat)
abbrev Weights := List (Nat × Nat)

def interval (p : Nat × Nat) (k : Nat) : Int :=
  if p.1 ≤ k ∧ k < p.2 then 1 else 0

-- The extra row at index 28 is usable on the sublevel length ≤ t.
def row (o : Order) (i k : Nat) : Int :=
  if i = 28 then -1 else
  interval (o[i]?.getD (0,0)) k -
    (if i = 0 then 0 else interval (o[i-1]?.getD (0,0)) k)

def rhs (t : Int) (i : Nat) : Int := if i = 28 then -t else 1

def weighted (f : Nat → Int) : Weights → Int
  | [] => 0
  | (i,w)::ws => (w : Int)*f i + weighted f ws

def lin {R : Type} [CommRing R] (c : Coeff) (x : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => lin c x n + (c n : R)*x n

def entail (o : Order) (t : Int) (sublevel : Bool) (goal : Coeff)
    (bound : Int) (den : Nat) (ws : Weights) : Bool :=
  den > 0 && ws.all (fun p => p.1 < (if sublevel then 29 else 28)) &&
  ((List.range 7).all fun k => weighted (fun i => row o i k) ws == (den : Int)*goal k) &&
  weighted (rhs t) ws ≥ (den : Int)*bound

def goodWitness (o : Order) (t : Int) (g : Array Int) : Bool :=
  g.size == 7 && g.toList.sum == t &&
    (List.range 28).all fun i =>
      ((List.range 7).map fun k => row o i k * (g[k]?.getD 0)).sum ≥ 1

def length {R : Type} [CommRing R] (g : Nat → R) := lin (fun _ => 1) g 7

def feasible {R : Type} [CommRing R] [LE R] (o : Order) (g : Nat → R) : Prop :=
  ∀ i < 28, 1 ≤ lin (row o i) g 7

def shortIntegral (o : Order) : Prop :=
  ∀ {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (g : Nat → R), feasible o g → length g < 40 →
    (∀ w, feasible o w → length g ≤ length w) → ∀ k < 7, ∃ z : Int, g k = (z : R)

def axis (k : Nat) (s : Int) (j : Nat) : Int := if j = k then s else 0

abbrev Multiplier := Nat × Weights
def checkAxis (o : Order) (t : Int) (k : Nat) (v : Int) (lo hi : Multiplier) : Bool :=
  entail o t true (axis k 1) v lo.1 lo.2 &&
  entail o t true (axis k (-1)) (-v) hi.1 hi.2

section
variable {R : Type} [CommRing R]

theorem lin_zero (x : Nat → R) (n : Nat) : lin (fun _ => 0) x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lin, ih, Ring.intCast_zero]; grind

theorem lin_addmul (f g : Coeff) (w : Int) (x : Nat → R) (n : Nat) :
    lin (fun k => w*f k+g k) x n = (w : R)*lin f x n + lin g x n := by
  induction n with
  | zero => simp [lin]; grind
  | succ n ih => simp only [lin, ih, Ring.intCast_add, Ring.intCast_mul]; grind

theorem lin_eq_scaled (f g : Coeff) (d : Int) (x : Nat → R) (n : Nat)
    (h : ∀ k < n, f k = d*g k) : lin f x n = (d : R)*lin g x n := by
  induction n with
  | zero => simp [lin]; grind
  | succ n ih =>
    have hn := h n (by omega)
    have hh := ih (fun k hk => h k (by omega))
    simp only [lin, hh, hn, Ring.intCast_mul]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_bounds (o : Order) (t : Int) (ws : Weights) (x : Nat → R)
    (h : ∀ p ∈ ws, (rhs t p.1 : R) ≤ lin (row o p.1) x 7) :
    (weighted (rhs t) ws : R) ≤ lin (fun k => weighted (fun i => row o i k) ws) x 7 := by
  induction ws with
  | nil => simp [weighted, lin_zero, Ring.intCast_zero]
  | cons p ws ih =>
    obtain ⟨i,w⟩ := p
    have hr := h (i,w) (by simp)
    have ht := ih (fun p hp => h p (by simp [hp]))
    have hw : (0:R) ≤ (w:R) := OrderedRing.natCast_nonneg
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hr hw
    simp only [weighted, lin_addmul, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast]
    grind_linarith

theorem entail_sound (o : Order) (t : Int) (sublevel : Bool) (goal : Coeff)
    (bound : Int) (den : Nat) (ws : Weights) (x : Nat → R)
    (ok : entail o t sublevel goal bound den ws = true)
    (h : ∀ i < (if sublevel then 29 else 28), (rhs t i : R) ≤ lin (row o i) x 7) :
    (bound : R) ≤ lin goal x 7 := by
  simp [entail, List.all_eq_true] at ok
  obtain ⟨⟨⟨hd, hi⟩, hc⟩, hb⟩ := ok
  have hs := sum_bounds o t ws x (fun p hp => h p.1 (hi p.1 p.2 hp))
  have he := lin_eq_scaled (fun k => weighted (fun i => row o i k) ws)
    goal (den : Int) x 7 (by simpa using hc)
  rw [he, Ring.intCast_natCast] at hs
  have hh : (((den : Int)*bound : Int) : R) ≤ (weighted (rhs t) ws : R) := by
    apply Classical.byContradiction
    intro hn
    have hlt : (weighted (rhs t) ws : R) < (((den : Int)*bound : Int) : R) := by grind
    have := OrderedRing.lt_of_intCast_lt_intCast _ _ hlt
    omega
  rw [Ring.intCast_mul, Ring.intCast_natCast] at hh
  have pos : (0:R) < (den:R) := OrderedRing.pos_natCast_of_pos _ hd
  apply Classical.byContradiction
  intro hn
  have smaller : lin goal x 7 < (bound : R) := by grind
  have bad := OrderedRing.mul_lt_mul_of_pos_left smaller pos
  grind_linarith

end

section Cases
variable {R : Type} [CommRing R]

private theorem cast_lin (row : Coeff) (w : Nat → Int) (n : Nat) :
    (lin row (fun i => (w i : R)) n) =
      (((List.range n).map (fun k => row k*w k)).sum : Int) := by
  induction n with
  | zero => simp [lin, Ring.intCast_zero]
  | succ n ih => simp [lin, List.range_succ, ih, Ring.intCast_add, Ring.intCast_mul]

private theorem axis_value (g : Nat → R) (k n : Nat) (s : Int) :
    lin (axis k s) g n = if k < n then (s : R)*g k else 0 := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    by_cases e : n=k
    · subst n
      simp [lin, ih, axis]; grind
    · by_cases less : k < n <;> simp [lin, ih, axis, e, less, show (k<n+1) ↔ (k<n) by omega,
          Ring.intCast_zero] <;> grind

private theorem negative_length (g : Nat → R) :
    lin (fun _ => -1) g 7 = -length g := by
  have h := lin_eq_scaled (fun _ => -1) (fun _ => 1) (-1) g 7 (by intros; decide)
  simp [length, Ring.intCast_neg, Ring.intCast_one] at *; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem lift_le {a b : Int} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  apply Classical.byContradiction
  intro hn
  have lt : (b : R) < (a : R) := by grind
  have := OrderedRing.lt_of_intCast_lt_intCast _ _ lt
  omega

private theorem witness_sound (o : Order) (t : Int) (w : Array Int)
    (ok : goodWitness o t w = true) :
    feasible o (fun i => ((w[i]?.getD 0 : Int) : R)) ∧
      length (fun i => ((w[i]?.getD 0 : Int) : R)) = (t : R) := by
  simp [goodWitness, List.all_eq_true] at ok
  obtain ⟨⟨size, total⟩, rows⟩ := ok
  constructor
  · intro i hi
    rw [cast_lin]
    simpa only [Ring.intCast_one] using (lift_le (R := R) (rows i hi))
  · unfold length
    rw [cast_lin]
    congr 1
    rw [← total]
    rw [← Array.sum_toList]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj
      have bound : i < w.size := by simpa using hj
      simp [bound]

theorem short_of_lower (o : Order) (d : Nat) (ws : Weights)
    (ok : entail o 0 false (fun _ => 1) 40 d ws = true) : shortIntegral o := by
  intro R _ _ _ _ _ _ g hg short _ k _
  have h := entail_sound o 0 false _ 40 d ws g ok (by
    intro i hi
    change i < 28 at hi
    simpa [rhs, show i ≠ 28 by omega, Ring.intCast_one] using hg i hi)
  change lin (fun _ => 1) g 7 < 40 at short
  grind_linarith

theorem short_of_witness (o : Order) (t : Int) (w : Array Int)
    (ok : goodWitness o t w = true)
    (axisCert : ∀ k < 7, ∃ lo hi, checkAxis o t k (w[k]?.getD 0) lo hi = true) :
    shortIntegral o := by
  intro R _ _ _ _ _ _ g hg _ best k hk
  obtain ⟨feas, eq⟩ := witness_sound (R := R) o t w ok
  have sub := best _ feas
  rw [eq] at sub
  have extended (i : Nat) (hi : i < 29) : (rhs t i : R) ≤ lin (row o i) g 7 := by
    by_cases h : i = 28
    · subst i
      change ((-t : Int) : R) ≤ lin (fun _ => -1) g 7
      rw [Ring.intCast_neg, negative_length]
      grind_linarith
    · simpa [rhs, h, Ring.intCast_one] using hg i (by omega)
  obtain ⟨lo, hi, cert⟩ := axisCert k hk
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
  have lower := entail_sound o t true _ _ _ _ g a extended
  have upper := entail_sound o t true _ _ _ _ g b extended
  refine ⟨w[k]?.getD 0, ?_⟩
  simp [axis_value, hk, Ring.intCast_one, Ring.intCast_neg] at lower upper
  grind_linarith

end Cases
end RulerLP
