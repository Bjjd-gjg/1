import Std

namespace MidpointGapEquations

structure Label where
  high : Int
  low : Int
  exp : Nat
  chain : Bool
  deriving BEq

def labels (t : Nat) : List Label :=
  (List.range (t+1)).map (fun i : Nat =>
    ⟨-((-1 : Int)^i) * 2^(t-i), 3*(i : Int), t-i, true⟩) ++
    [⟨0,-4,0,false⟩, ⟨2^t,1,t,false⟩, ⟨-(2^t),18,t,false⟩, ⟨-(2^t),27,t,false⟩]

abbrev Pair := Label × Label

def pairs : List Label → List Pair
  | [] => []
  | x :: xs => ((x::xs).map (fun y => (x,y))) ++ pairs xs

def carry (p q : Pair) : Int := p.1.high + p.2.high - q.1.high - q.2.high

def base (t : Nat) (p q : Pair) : Int :=
  (3*(t : Int)+40)*carry p q + p.1.low + p.2.low - q.1.low - q.2.low

def positions (t : Nat) (p q : Pair) :=
  ([0,t,p.1.exp,p.2.exp,q.1.exp,q.2.exp] : List Nat).mergeSort (· ≤ ·)

def gaps (ns : List Nat) := ns.zip ns.tail

def compact (t : Nat) (p q : Pair) : Bool :=
  (gaps (positions t p q)).all (fun (a,b) => b-a ≤ 4)

def onLeft (l : Label) (b : Nat) : Int :=
  if l.chain && l.exp < b then 1 else 0

def coeffs (t : Nat) (p q : Pair) : List Int :=
  ((gaps (positions t p q)).filter (fun (a,b) => b-a ≥ 3)).map (fun (_,b) =>
    carry p q + onLeft p.1 b + onLeft p.2 b - onLeft q.1 b - onLeft q.2 b)

def rejects (v : Int) (as : List Int) : Bool :=
  v % 6 != 0 || ((v > 0) && as.all (fun a => a ≥ 0)) ||
    ((v < 0) && as.all (fun a => a ≤ 0))

def checkPair (t : Nat) (p q : Pair) : Bool :=
  p == q || carry p q < -1 || carry p q > 1 || !compact t p q ||
    rejects (base t p q) (coeffs t p q)

private theorem smallTable : (List.range 11).all (fun j =>
    let t := 4+2*j
    let ps := pairs (labels t)
    ps.all (fun p => ps.all (checkPair t p))) = true := by decide +native

def eval : List Int → List Nat → Int
  | a::as, z::zs => a*(z : Int) + eval as zs
  | _, _ => 0

private theorem eval_nonneg {as : List Int} (h : as.all (fun a => decide (a ≥ 0)) = true)
    (zs : List Nat) : 0 ≤ eval as zs := by
  induction as generalizing zs with
  | nil => simp [eval]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases zs with
    | nil => simp [eval]
    | cons z zs =>
      have hp := Int.mul_nonneg h.1 (Int.natCast_nonneg z)
      have ht := ih h.2 zs
      simp only [eval]
      omega

private theorem eval_nonpos {as : List Int} (h : as.all (fun a => decide (a ≤ 0)) = true)
    (zs : List Nat) : eval as zs ≤ 0 := by
  induction as generalizing zs with
  | nil => simp [eval]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases zs with
    | nil => simp [eval]
    | cons z zs =>
      have hp := Int.mul_nonpos_of_nonpos_of_nonneg h.1 (Int.natCast_nonneg z)
      have ht := ih h.2 zs
      simp only [eval]
      omega

/-- Extending any large gaps by arbitrary even nonnegative amounts
    cannot solve the low-part equality of a surviving compressed template. -/
theorem no_extensions {j : Nat} (hj : j < 11) (p q : Pair)
    (hp : p ∈ pairs (labels (4+2*j))) (hq : q ∈ pairs (labels (4+2*j)))
    (hne : (p == q) = false) (lo : -1 ≤ carry p q) (hi : carry p q ≤ 1)
    (hc : compact (4+2*j) p q = true) (zs : List Nat) :
    base (4+2*j) p q + 6*eval (coeffs (4+2*j) p q) zs ≠ 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp smallTable j (List.mem_range.mpr hj)) p hp) q hq
  have hl : ¬ carry p q < -1 := by omega
  have hh : ¬ carry p q > 1 := by omega
  simp [checkPair, hne, hl, hh, hc, rejects, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with (h | ⟨hv,ha⟩) | ⟨hv,ha⟩
  · omega
  · have h' := eval_nonneg (as := coeffs (4+2*j) p q) (by simpa using ha) zs
    omega
  · have h' := eval_nonpos (as := coeffs (4+2*j) p q) (by simpa using ha) zs
    omega

end MidpointGapEquations
#check MidpointGapEquations.no_extensions
#print axioms MidpointGapEquations.no_extensions
