import Std

namespace PinnedSecondOrder

/-- Nine times each physical coordinate; this list keeps the labels in construction order. -/
def scaled (t : Nat) : List Int :=
  let b : Int := 3*(t : Int)+40
  let c : Int := b*2^t
  (List.range (t+1)).map (fun (i : Nat) =>
    c+3*(i : Int) - ((-1 : Int)^i)*b*2^(t-i)) ++ [c-4, 2*c+1, 18, 27]

/-- All unordered label pairs, including two copies of the same label. -/
def sums : List Int → List Int
  | [] => []
  | x :: xs => ((x :: xs).map (fun y => x+y)) ++ sums xs

def rising : List Int → Bool
  | [] | [_] => true
  | x :: y :: xs => decide (x < y) && rising (y :: xs)

private theorem rising_strict (xs : List Int) (ok : rising xs = true) :
    xs.Pairwise (· < ·) := by
  match xs with
  | [] => exact .nil
  | [x] => simp
  | x :: y :: rest =>
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at ok
    have tail := rising_strict (y :: rest) ok.2
    refine List.pairwise_cons.mpr ⟨?_, tail⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · simpa [h] using ok.1
    · exact Int.lt_trans ok.1 ((List.pairwise_cons.mp tail).1 a h)

def check (t : Nat) := rising ((sums (scaled t)).mergeSort (· ≤ ·))

private theorem table : (List.range 103).all (fun j => check (4+2*j)) = true := by
  decide +native

theorem finite_sidon {j : Nat} (hj : j < 103) : (sums (scaled (4+2*j))).Nodup := by
  have ok := List.all_eq_true.mp table j (List.mem_range.mpr hj)
  have strict := rising_strict _ ok
  have nd := strict.imp (fun h => Int.ne_of_lt h)
  exact (List.mergeSort_perm _ _).nodup_iff.mp nd

end PinnedSecondOrder
#check PinnedSecondOrder.finite_sidon
#print axioms PinnedSecondOrder.finite_sidon
