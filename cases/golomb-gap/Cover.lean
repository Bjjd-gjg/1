import Std

namespace RulerCover

def labels (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map (fun j => (i,j))

def dist (marks : List Nat) (p : Nat × Nat) : Nat :=
  marks.getD p.2 0 - marks.getD p.1 0

def order (marks : List Nat) : List (Nat × Nat) :=
  (labels marks.length).mergeSort (fun p q => dist marks p ≤ dist marks q)

-- Carry max_{i<j}(d_i-2i), initially 0. Distances are already sorted.
def packed (rank : Nat) (previousMaximum : Int) : List Nat → Bool
  | [] => true
  | d::ds =>
    let offset : Int := (d : Int) - 2*(rank : Int)
    offset ≥ 0 && offset+1 ≥ previousMaximum &&
      packed (rank+1) (max previousMaximum offset) ds

def accepts (marks : List Nat) : Bool :=
  let ds := ((labels marks.length).map (dist marks)).mergeSort
  packed 1 0 ds

-- a new mark appended after k existing ones leaves 7-k further marks.
def choices (marks : List Nat) : List Nat :=
  let k := marks.length
  let lower := ((marks.zipIdx.map (fun (a,i) => a + (k-i+1)*(k-i))).foldl max 0)
  let start := if k == 7 then max lower (marks.getLast! + marks.getD 1 0 + 1) else lower
  let stop := 80 - (8-k)*(7-k)
  (List.range' start (stop-start)).filter (fun y => accepts (marks++[y]))

def search (p : List Nat) : Nat → List (List Nat)
  | 0 => [p]
  | n+1 => (choices p).flatMap fun y => search (p++[y]) n

def path (p : List Nat) : List Nat → Prop
  | [] => True
  | y::rest => y ∈ choices p ∧ path (p++[y]) rest

theorem search_complete (p tail : List Nat) (h : path p tail) :
    p++tail ∈ search p tail.length := by
  induction tail generalizing p with
  | nil => simp [search]
  | cons y rest ih =>
    obtain ⟨hc, hp⟩ := h
    apply List.mem_flatMap.mpr
    exact ⟨y, hc, by simpa [List.append_assoc] using ih (p++[y]) hp⟩

-- If packed accepts, equal adjacent integer distances are already impossible.
-- Conversely the following hypotheses suffice even for the initial recursion.
theorem packed_of_bounds (ds : List Nat) (r : Nat) (m : Int)
    (base : ∀ j : Fin ds.length,
      0 ≤ (ds[j.val] : Int)-2*((r+j.val : Nat) : Int))
    (initial : ∀ j : Fin ds.length,
      m ≤ (ds[j.val] : Int)-2*((r+j.val : Nat) : Int)+1)
    (blocks : ∀ i j : Fin ds.length, i < j →
      (ds[i.val] : Int)-2*((r+i.val : Nat) : Int) ≤
      (ds[j.val] : Int)-2*((r+j.val : Nat) : Int)+1) :
    packed r m ds = true := by
  induction ds generalizing r m with
  | nil => rfl
  | cons v vs ih =>
    have b0 := base ⟨0, by simp⟩
    have i0 := initial ⟨0, by simp⟩
    simp only [List.getElem_cons_zero, Nat.add_zero] at b0 i0
    simp only [packed, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨b0, i0⟩, ih _ _ ?_ ?_ ?_⟩
    · intro j
      have h := base j.succ
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · intro j
      have a := initial j.succ
      have b := blocks ⟨0, by simp⟩ j.succ (by simp)
      simp [Nat.add_comm, Nat.add_left_comm] at a b ⊢
      omega
    · intro i j hij
      have h := blocks i.succ j.succ (by simpa using hij)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end RulerCover

-- Emit a sorted, deduplicated order-code set for comparison with the archive.
-- Each digit is an endpoint pair i*8+j in base 64, in distance order.
def main : IO Unit := do
  let points := RulerCover.search [0] 7
  let mut codes : Std.TreeSet Nat := ∅
  for p in points do
    let code := (RulerCover.order p).foldl (fun z (i,j) => z*64+i*8+j) 0
    codes := codes.insert code
  IO.println s!"{points.length} {codes.size}"
  for c in codes do IO.println c
