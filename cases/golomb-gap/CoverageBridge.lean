import Cover
import Proof

namespace RulerCover
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

def marksTo (y : Nat → Nat) (n : Nat) := (List.range n).map y

theorem marksTo_succ (y : Nat → Nat) (n : Nat) :
    marksTo y (n+1) = marksTo y n ++ [y n] := by simp [marksTo, List.range_succ]

private theorem foldMax_le (l : List Nat) (a z : Nat) (ha : a ≤ z)
    (h : ∀ b ∈ l, b ≤ z) : l.foldl max a ≤ z := by
  induction l generalizing a with
  | nil => exact ha
  | cons k ks ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨ha, h k (by simp)⟩
    · intro b hb
      exact h b (by simp [hb])

theorem step_mem (y : Nat → Nat) (k : Nat)
    (lower : ∀ i < k, y i + (k-i+1)*(k-i) ≤ y k)
    (upper : y k + (8-k)*(7-k) < 80)
    (orient : k = 7 → y (k-1)+y 1 < y k)
    (packedNext : accepts (marksTo y (k+1)) = true) :
    y k ∈ choices (marksTo y k) := by
  have len : (marksTo y k).length = k := by simp [marksTo]
  simp only [choices, len, List.mem_filter, List.mem_range'_1]
  refine ⟨⟨?_, ?_⟩, by rwa [← marksTo_succ]⟩
  · have lb : ((marksTo y k).zipIdx.map (fun (a,i) => a+(k-i+1)*(k-i))).foldl max 0 ≤ y k := by
      apply foldMax_le _ _ _ (by omega)
      intro v hv
      obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp hv
      have idx := List.snd_lt_of_mem_zipIdx hi
      simp [marksTo] at idx
      have val := List.fst_eq_of_mem_zipIdx hi
      simp [marksTo] at val
      simpa [val] using lower i idx
    split
    · rename_i eq
      have h7 : k = 7 := by simpa using eq
      subst k
      simpa [marksTo, List.range_succ] using
        (show max (((marksTo y 7).zipIdx.map (fun (a,i) => a+(7-i+1)*(7-i))).foldl max 0)
          (y 6+y 1+1) ≤ y 7 from Nat.max_le.mpr ⟨lb, orient rfl⟩)
    · exact lb
  · omega

theorem search_of_steps (y : Nat → Nat) (k n : Nat)
    (h : ∀ j, k ≤ j → j < k+n → y j ∈ choices (marksTo y j)) :
    marksTo y (k+n) ∈ search (marksTo y k) n := by
  induction n generalizing k with
  | zero => simp [search]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨y k, h k (by omega) (by omega), ?_⟩
    rw [← marksTo_succ, show k+(n+1) = k+1+n by omega]
    apply ih
    intro j hj hj'
    apply h <;> omega

theorem rounded_mem_search (y : Nat → Nat) (zero : y 0 = 0) (cap : y 7 < 80)
    (spans : ∀ i k, i ≤ k → k < 8 → y i + (k-i+1)*(k-i) ≤ y k)
    (orient : y 6+y 1 < y 7)
    (packing : ∀ k, 1 ≤ k → k < 8 → accepts (marksTo y (k+1)) = true) :
    marksTo y 8 ∈ search [0] 7 := by
  have hr : marksTo y 1 = [0] := by simp [marksTo, List.range_succ, zero]
  rw [← hr]
  apply search_of_steps y 1 7
  intro k hk h8
  apply step_mem y k
  · intro i hi
    exact spans i k (by omega) h8
  · have h := spans k 7 (by omega) (by omega)
    have he : 7-k+1 = 8-k := by omega
    rw [he] at h
    omega
  · intro eq
    subst k
    exact orient
  · exact packing k hk h8

abbrev Edge := Nat × Nat
def edgeOK (n : Nat) (p : Edge) := p.1 < p.2 ∧ p.2 < n
def distance {R : Type} [Sub R] (x : Nat → R) (p : Edge) := x p.2-x p.1

structure Separated {R : Type} [CommRing R] [LE R] (n : Nat) (x : Nat → R) : Prop where
  positive : ∀ p, edgeOK n p → 1 ≤ distance x p
  apart : ∀ p q, edgeOK n p → edgeOK n q → p ≠ q →
    distance x p+1 ≤ distance x q ∨ distance x q+1 ≤ distance x p

private theorem edge_mem {p : Edge} {n : Nat} : p ∈ labels n ↔ edgeOK n p := by
  obtain ⟨i,j⟩ := p
  simp [labels, edgeOK]
  omega

private theorem order_ok {y : Nat → Nat} {n : Nat} {p : Edge}
    (h : p ∈ order (marksTo y n)) : edgeOK n p := by
  have hh := (List.mergeSort_perm _ _).mem_iff.mp h
  apply edge_mem.mp
  simpa [marksTo] using hh

private theorem read_dist (y : Nat → Nat) (p : Edge) (hp : edgeOK n p) :
    dist (marksTo y n) p = y p.2-y p.1 := by
  obtain ⟨hij,hj⟩ := hp
  have hi : p.1 < n := by omega
  simp [dist, marksTo, List.getD_eq_getElem?_getD, hi, hj]

private theorem length_labels (n : Nat) (hn : n ≤ 8) :
    2*(labels n).length = n*(n-1) := by
  have all : ∀ k : Fin 9, 2*(labels k.val).length = k.val*(k.val-1) := by decide +kernel
  exact all ⟨n, by omega⟩

section Geometry
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem rounded_gap (x : Nat → R) (y : Nat → Nat) (hp : edgeOK n p)
    (s : Separated n x) (cells : ∀ i < n, RulerRounding.floorCell (x i) (y i : R)) :
    y p.1 ≤ y p.2 := by
  obtain ⟨hij,hj⟩ := hp
  have hi : p.1 < n := by omega
  have h := s.positive p ⟨hij,hj⟩
  unfold distance at h
  have hh := RulerRounding.preserves_positive _ _ _ _ (cells _ hi) (cells _ hj) (by grind_linarith)
  have := OrderedRing.lt_of_natCast_lt_natCast _ _ hh
  omega

theorem ordered_real (x : Nat → R) (y : Nat → Nat) (hn : n ≤ 8)
    (s : Separated n x) (cells : ∀ i < n, RulerRounding.floorCell (x i) (y i : R)) :
    (order (marksTo y n)).Pairwise (fun p q => distance x p+1 ≤ distance x q) := by
  let l := order (marksTo y n)
  have nod : l.Nodup := by
    have finite : ∀ k : Fin 9, (labels k.val).Nodup := by decide +kernel
    have perm := List.mergeSort_perm (labels (marksTo y n).length)
      (fun a b => decide (dist (marksTo y n) a ≤ dist (marksTo y n) b))
    apply perm.nodup_iff.mpr
    simpa [marksTo] using finite ⟨n, by omega⟩
  have ord : l.Pairwise (fun p q => dist (marksTo y n) p ≤ dist (marksTo y n) q) := by
    simpa only [l, order, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun p q => decide (dist (marksTo y n) p ≤ dist (marksTo y n) q))
        (by intros; simp_all; omega) (by intros; simp; omega) (labels (marksTo y n).length))
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  change distance x l[i]+1 ≤ distance x l[j]
  let p := l[i]
  let q := l[j]
  have hp : edgeOK n p := order_ok (List.getElem_mem hi)
  have hq : edgeOK n q := order_ok (List.getElem_mem hj)
  have ne : p ≠ q := List.pairwise_iff_getElem.mp nod i j hi hj hij
  rcases s.apart p q hp hq ne with h|h
  · exact h
  · have hp1 := cells p.1 (Nat.lt_trans hp.1 hp.2)
    have hq1 := cells q.1 (Nat.lt_trans hq.1 hq.2)
    have reverse := RulerRounding.preserves_order _ _ _ _ _ _ _ _
      hq1 (cells q.2 hq.2) hp1 (cells p.2 hp.2) h
    have forward : dist (marksTo y n) p ≤ dist (marksTo y n) q :=
      List.pairwise_iff_getElem.mp ord i j hi hj hij
    rw [read_dist y p hp, read_dist y q hq] at forward
    have yp := rounded_gap x y hp s cells
    have yq := rounded_gap x y hq s cells
    have hh := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ forward
    have csub {v w : Nat} (hw : w ≤ v) : ((v-w : Nat) : R) = (v : R)-(w : R) := by
      simpa only [Semiring.ofNat_eq_natCast] using (Ring.ofNat_sub (α := R) hw)
    rw [csub yp, csub yq] at hh
    grind_linarith

private theorem rank_gap (l : List Edge) (x : Nat → R)
    (ord : l.Pairwise (fun p q => distance x p+1 ≤ distance x q))
    (i j : Nat) (hij : i ≤ j) (hj : j < l.length) :
    distance x (l.getD i (0,0)) + ((j-i : Nat) : R) ≤ distance x (l.getD j (0,0)) := by
  let u := fun k => distance x (l.getD k (0,0))
  have h := RulerRounding.chain_span u i (j-i) (by
    intro v hv
    have hi : i+v < l.length := by omega
    have hk : i+v+1 < l.length := by omega
    have := List.pairwise_iff_getElem.mp ord (i+v) (i+v+1) hi hk (by omega)
    simpa [u, List.getD_eq_getElem?_getD, hi, hk] using this)
  simpa [u, Nat.add_sub_of_le hij] using h

private theorem positive_rank (l : List Edge) (x : Nat → R)
    (ord : l.Pairwise (fun p q => distance x p+1 ≤ distance x q))
    (pos : ∀ p ∈ l, 1 ≤ distance x p) (j : Nat) (hj : j < l.length) :
    ((j : R)+1) ≤ distance x (l.getD j (0,0)) := by
  have h0 : 0 < l.length := by omega
  have h := rank_gap l x ord 0 j (by omega) hj
  have p := pos l[0] (List.getElem_mem h0)
  simp only [Nat.sub_zero] at h
  have e : l.getD 0 (0,0) = l[0] := by simp [List.getD_eq_getElem?_getD, h0]
  rw [e] at h
  grind_linarith

theorem prefix_packed (x : Nat → R) (y : Nat → Nat) (hn : n ≤ 8)
    (s : Separated n x) (cells : ∀ i < n, RulerRounding.floorCell (x i) (y i : R)) :
    accepts (marksTo y n) = true := by
  let l := order (marksTo y n)
  let val := dist (marksTo y n)
  have ord := ordered_real x y hn s cells
  have rel : l.map val = ((labels (marksTo y n).length).map val).mergeSort := by
    apply List.map_mergeSort (r := fun a b => decide (val a ≤ val b))
    intros; rfl
  unfold accepts
  rw [← rel]
  let p := fun j => l.getD j (0,0)
  have valid (j : Nat) (hj : j < l.length) : edgeOK n (p j) := by
    apply order_ok (y := y)
    change l.getD j (0,0) ∈ l
    simp [List.getD_eq_getElem?_getD, hj]
  have cv (i : Nat) (hi : i < n) : RulerRounding.floorCell (x i) ((y i : Int) : R) := by
    simpa only [Ring.intCast_natCast] using cells i hi
  have natval (j : Nat) (hj : j < l.length) :
      (val (p j) : Int) = (y (p j).2 : Int) - (y (p j).1 : Int) := by
    rw [show val (p j) = y (p j).2 - y (p j).1 from read_dist y _ (valid j hj)]
    exact Int.ofNat_sub (rounded_gap x y (valid j hj) s cells)
  have rankBound (j : Nat) (hj : j < l.length) : 2*((j : Int)+1) ≤ (val (p j) : Int) := by
    have v := valid j hj
    have hh := positive_rank l x ord (fun a ha => s.positive a (order_ok ha)) j hj
    have span : (((j : Int)+1 : Int) : R) ≤ x (p j).2 - x (p j).1 := by
      simpa [distance, p, Ring.intCast_add, Ring.intCast_one, Ring.intCast_natCast] using hh
    rw [natval j hj]
    exact RulerRounding.segment_packing _ _ _ _ _ (cv _ (Nat.lt_trans v.1 v.2)) (cv _ v.2) span
  have cmp (i j : Nat) (hij : i < j) (hj : j < l.length) :
      2*((j : Int)-(i : Int))-1 ≤ (val (p j) : Int) - (val (p i) : Int) := by
    have hi : i < l.length := by omega
    have vi := valid i hi
    have vj := valid j hj
    have span0 := rank_gap l x ord i j (by omega) hj
    have span : (((j : Int)-(i : Int) : Int) : R) ≤
        (x (p j).2-x (p j).1)-(x (p i).2-x (p i).1) := by
      rw [← Int.ofNat_sub (by omega : i ≤ j), Ring.intCast_natCast]
      change distance x (p i)+((j-i : Nat) : R) ≤ distance x (p j) at span0
      unfold distance at span0
      grind_linarith
    rw [natval i hi, natval j hj]
    exact RulerRounding.block_packing _ _ _ _ _ _ _ _ _
      (cv _ (Nat.lt_trans vi.1 vi.2)) (cv _ vi.2) (cv _ (Nat.lt_trans vj.1 vj.2)) (cv _ vj.2) span
  apply packed_of_bounds
  · intro j
    have hj : j.val < l.length := by simpa using j.isLt
    have h := rankBound j.val hj
    simp [p, List.getD_eq_getElem?_getD, hj] at h
    simp; omega
  · intro j
    have hj : j.val < l.length := by simpa using j.isLt
    have h := rankBound j.val hj
    simp [p, List.getD_eq_getElem?_getD, hj] at h
    simp; omega
  · intro i j hij
    have hi : i.val < l.length := by simpa using i.isLt
    have hj : j.val < l.length := by simpa using j.isLt
    have h := cmp i.val j.val hij hj
    simp [p, List.getD_eq_getElem?_getD, hi, hj] at h
    simp; omega

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem window {x : Nat → R} (s : Separated 8 x) (a n : Nat) (hn : a+n ≤ 8) :
    Separated n (fun k => x (a+k)) := by
  let shift := fun (p : Edge) => (a+p.1, a+p.2)
  have ok (p : Edge) (hp : edgeOK n p) : edgeOK 8 (shift p) := by
    simp [shift, edgeOK] at hp ⊢
    omega
  constructor
  · intro p hp
    exact s.positive (shift p) (ok p hp)
  · intro p q hp hq ne
    apply s.apart (shift p) (shift q) (ok p hp) (ok q hq)
    simpa [shift, Prod.ext_iff] using ne

private theorem mono_marks (x : Nat → R) (s : Separated 8 x) (i j : Nat) (le : i ≤ j)
    (top : j < 8) : x i ≤ x j := by
  by_cases eq : i = j
  · simp [eq]
  · have h := s.positive (i,j) ⟨by omega, top⟩
    change 1 ≤ x j-x i at h
    grind_linarith

theorem rounded_span (x : Nat → R) (y : Nat → Nat) (s : Separated 8 x)
    (cells : ∀ i < 8, RulerRounding.floorCell (x i) (y i : R))
    (a b : Nat) (ab : a ≤ b) (hb : b < 8) :
    y a+(b-a+1)*(b-a) ≤ y b := by
  by_cases eq : a=b
  · simp [eq]
  let n := b-a+1
  let xx := fun i => x (a+i)
  let yy := fun i => y (a+i)
  let l := order (marksTo yy n)
  have hn : a+n ≤ 8 := by dsimp [n]; omega
  have sub : Separated n xx := window (R := R) s a n hn
  have subCells : ∀ i < n, RulerRounding.floorCell (xx i) (yy i : R) := by
    intro i hi
    exact cells _ (by omega)
  have ord := ordered_real xx yy (by omega : n ≤ 8) sub subCells
  have hlen : 2*l.length = n*(n-1) := by
    simpa [l, order, marksTo] using length_labels n (by omega)
  have hl : 0 < l.length := by
    have nz : n*(n-1) ≠ 0 := Nat.mul_ne_zero (by dsimp [n]; omega) (by dsimp [n]; omega)
    omega
  let j := l.length-1
  have hj : j < l.length := by dsimp [j]; omega
  let last := l.getD j (0,0)
  have mem : last ∈ l := by simp [last, List.getD_eq_getElem?_getD, hj]
  have valid := order_ok mem
  have r := positive_rank l xx ord (fun p hp => sub.positive p (order_ok hp)) j hj
  have lower := mono_marks x s a (a+last.1) (by omega)
    (by have := valid.1; have := valid.2; omega)
  have upper := mono_marks x s (a+last.2) b (by have := valid.2; dsimp [n] at *; omega) hb
  have js : j+1 = l.length := by dsimp [j]; omega
  have hh : ((l.length : Int) : R) ≤ x b-x a := by
    rw [Ring.intCast_natCast, ← js, Semiring.natCast_succ]
    change (j : R)+1 ≤ x (a+last.2)-x (a+last.1) at r
    grind_linarith
  have aa : RulerRounding.floorCell (x a) ((y a : Int) : R) := by
    simpa [Ring.intCast_natCast] using cells a (by omega)
  have bb : RulerRounding.floorCell (x b) ((y b : Int) : R) := by
    simpa [Ring.intCast_natCast] using cells b hb
  have pack := RulerRounding.segment_packing _ _ _ _ _ aa bb hh
  have pred : n-1 = b-a := by dsimp [n]
  rw [pred] at hlen
  change 2*l.length = (b-a+1)*(b-a) at hlen
  omega

/-- A separated, anchored, short ruler in canonical orientation has a rounded
    representative in the actual finite search, preserving the distance order. -/
theorem short_in_search (x : Nat → R) (s : Separated 8 x)
    (zero : x 0 = 0) (short : x 7 < 40) (orient : x 1-x 0+1 ≤ x 7-x 6) :
    ∃ y : Nat → Nat, marksTo y 8 ∈ search [0] 7 ∧
      (∀ i < 8, RulerRounding.floorCell (x i) (y i : R)) ∧
      (order (marksTo y 8)).Pairwise (fun p q => distance x p+1 ≤ distance x q) := by
  have ex (i : Nat) : ∃ v : Nat, i < 8 → v < 80 ∧ RulerRounding.floorCell (x i) (v : R) := by
    by_cases hi : i < 8
    · have lo := mono_marks x s 0 i (by omega) hi
      have top := mono_marks x s i 7 (by omega) (by decide)
      rw [zero] at lo
      obtain ⟨v, hv⟩ := RulerRounding.exists_bounded_cell (R := R) 80 (x i)
        (by grind_linarith) (by grind_linarith)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let y i := Classical.choose (ex i)
  have spec (i : Nat) (hi : i < 8) : y i < 80 ∧ RulerRounding.floorCell (x i) (y i : R) :=
    Classical.choose_spec (ex i) hi
  have cells := fun i hi => (spec i hi).2
  have c0 := cells 0 (by decide)
  have y0 : y 0 = 0 := by
    unfold RulerRounding.floorCell at c0
    have h : (y 0 : R) ≤ ((0 : Nat) : R) := by
      rw [Semiring.natCast_zero]; rw [zero] at c0; grind_linarith
    have := OrderedRing.le_of_natCast_le_natCast _ _ h
    omega
  have rev := RulerRounding.preserves_order _ _ _ _ _ _ _ _ c0 (cells 1 (by decide))
    (cells 6 (by decide)) (cells 7 (by decide)) orient
  have ro : y 6+y 1 < y 7 := by
    have hc : ((y 6+y 1 : Nat) : R) < (y 7 : R) := by
      rw [Semiring.natCast_add]; rw [y0, Semiring.natCast_zero] at rev; grind_linarith
    exact OrderedRing.lt_of_natCast_lt_natCast _ _ hc
  refine ⟨y, rounded_mem_search y y0 (spec 7 (by decide)).1
    (rounded_span x y s cells) ro ?_, cells, ordered_real x y (by decide) s cells⟩
  intro k _ hk
  apply prefix_packed x y (by omega)
  · simpa using window (R := R) s 0 (k+1) (by omega)
  · intro i hi
    exact cells i (by omega)

def mirror (x : Nat → R) (i : Nat) := x 7-x (7-i)

private def reflectEdge (p : Edge) : Edge := (7-p.2,7-p.1)

private theorem reflect_ok (p : Edge) (h : edgeOK 8 p) : edgeOK 8 (reflectEdge p) := by
  simp [reflectEdge, edgeOK] at *
  omega

private theorem reflect_twice (p : Edge) (h : edgeOK 8 p) : reflectEdge (reflectEdge p) = p := by
  obtain ⟨i,j⟩ := p
  simp [reflectEdge, edgeOK] at *
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem mirror_dist (x : Nat → R) (p : Edge) :
    distance (mirror x) p = distance x (reflectEdge p) := by
  unfold distance mirror reflectEdge
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mirror_separated (x : Nat → R) (s : Separated 8 x) : Separated 8 (mirror x) := by
  constructor
  · intro p hp
    rw [mirror_dist]
    exact s.positive _ (reflect_ok p hp)
  · intro p q hp hq ne
    rw [mirror_dist, mirror_dist]
    apply s.apart _ _ (reflect_ok p hp) (reflect_ok q hq)
    intro he
    have eq := congrArg reflectEdge he
    rw [reflect_twice p hp, reflect_twice q hq] at eq
    exact ne eq

/-- For either orientation of an arbitrary short ruler, the enumerator
    contains a representative of its order up to reflection. -/
theorem short_covered (x : Nat → R) (s : Separated 8 x)
    (zero : x 0 = 0) (short : x 7 < 40) :
    ∃ z : Nat → R, (z = x ∨ z = mirror x) ∧
      ∃ m ∈ search [0] 7,
        m.length = 8 ∧ (order m).Pairwise (fun p q => distance z p+1 ≤ distance z q) := by
  have alt := s.apart (0,1) (6,7) (by unfold edgeOK; decide) (by unfold edgeOK; decide) (by decide)
  change x 1-x 0+1 ≤ x 7-x 6 ∨ x 7-x 6+1 ≤ x 1-x 0 at alt
  rcases alt with h|h
  · obtain ⟨y,hy,_,ord⟩ := short_in_search x s zero short h
    exact ⟨x, Or.inl rfl, marksTo y 8,hy,by simp [marksTo],ord⟩
  · have h0 : mirror x 0 = 0 := by simp [mirror]; grind
    have h7 : mirror x 7 < 40 := by simp [mirror, zero]; grind_linarith
    have orient : mirror x 1-mirror x 0+1 ≤ mirror x 7-mirror x 6 := by
      simp [mirror]; grind_linarith
    obtain ⟨y,hy,_,ord⟩ := short_in_search (mirror x) (mirror_separated x s) h0 h7 orient
    exact ⟨mirror x, Or.inr rfl, marksTo y 8,hy,by simp [marksTo],ord⟩

end Geometry
end RulerCover

#check RulerCover.short_covered
#print axioms RulerCover.short_covered
