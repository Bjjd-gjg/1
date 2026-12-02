import Std

-- The first thirteen marks are from Notik v4, data/rounding/points.jsonl.
-- All integers below use a common denominator of six.
namespace SixEndpoint
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Edge := Nat × Nat
def order : List Edge := [(5,6),(11,12),(10,11),(1,2),(9,10),(10,12),(3,4),(2,3),(9,11),(9,12),(1,3),(7,8),(2,4),(4,5),(0,1),(4,6),(1,4),(0,2),(3,5),(3,6),(0,3),(2,5),(6,7),(2,6),(5,7),(1,5),(0,4),(1,6),(8,9),(8,10),(6,8),(5,8),(8,11),(4,7),(8,12),(0,5),(7,9),(0,6),(3,7),(7,10),(7,11),(4,8),(2,7),(7,12),(1,7),(3,8),(2,8),(1,8),(6,9),(0,7),(5,9),(6,10),(5,10),(6,11),(5,11),(6,12),(5,12),(0,8),(4,9),(4,10),(3,9),(4,11),(4,12),(3,10),(2,9),(3,11),(3,12),(1,9),(2,10),(2,11),(1,10),(2,12),(1,11),(1,12),(0,9),(0,10),(0,11),(0,12),(12,13),(11,13),(10,13),(9,13),(8,13),(7,13),(6,13),(5,13),(4,13),(3,13),(2,13),(1,13),(0,13),(13,14),(12,14),(11,14),(10,14),(9,14),(8,14),(14,15),(7,14),(6,14),(5,14),(4,14),(3,14),(2,14),(1,14),(0,14),(13,15),(12,15),(11,15),(10,15),(9,15),(8,15),(7,15),(6,15),(5,15),(4,15),(3,15),(2,15),(1,15),(0,15)]
def nums (i : Nat) : Int := [0,124,158,216,268,384,398,630,733,1022,1062,1088,1108,2222,4450,8173].getD i 0
def distance {R} [Sub R] (x : Nat → R) (e : Edge) := x e.2-x e.1
def unitChamber {R} [CommRing R] [LE R] (x : Nat → R) := x 0=0 ∧
  (∀ e ∈ order, 1≤distance x e) ∧ order.Pairwise (fun a b => distance x a+1≤distance x b)

theorem all_edges : order.Perm ((List.range 16).flatMap fun j => (List.range j).map fun i => (i,j)) := by decide +kernel
theorem gapCheck : order.Pairwise (fun a b => distance nums a+6≤distance nums b) := by decide +kernel
theorem posCheck : order.all (fun e => decide (6≤distance nums e)) = true := by decide +kernel

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
def point (i : Nat) : F := (nums i : F)/6
private theorem castMono {a b : Int} (h : a≤b) : (a:F)≤(b:F) := by
  have hh := OrderedRing.nonneg_intCast_of_nonneg (R:=F) (b-a) (by omega)
  rw [Ring.intCast_sub] at hh; grind_linarith

theorem feasible : unitChamber (point (F:=F)) := by
  have scaled (i) : (6:F)*point i = (nums i:F) := by dsimp [point]; grind
  have d (e : Edge) : (6:F)*distance point e = (distance nums e : Int) := by
    unfold distance; rw [Ring.intCast_sub]; have := scaled e.1; have := scaled e.2; grind
  refine ⟨by have h := scaled 0; change _ = ((0:Int):F) at h; grind, ?_, ?_⟩
  · intro e he; have hh := List.all_eq_true.mp posCheck e he
    have h := castMono (F:=F) (of_decide_eq_true hh); have := d e; grind
  · apply gapCheck.imp; intro a b h; have z := castMono (F:=F) h
    rw [Ring.intCast_add] at z; have := d a; have := d b; grind

theorem unique (x : Nat → F) (h : unitChamber x) :
    8173≤6*x 15 ∧ (6*x 15≤8173 → ∀ i≤15, x i=point i) := by
  obtain ⟨zero,_,pairs⟩ := h
  have r4 : (x 2-x 1)+1≤(x 10-x 9) := List.pairwise_iff_getElem.mp pairs 3 4 (by decide) (by decide) (by decide)
  let s4 := (x 10-x 9)-(x 2-x 1)-1
  have nn4 : 0≤s4 := by dsimp [s4]; grind_linarith
  have r5 : (x 10-x 9)+1≤(x 12-x 10) := List.pairwise_iff_getElem.mp pairs 4 5 (by decide) (by decide) (by decide)
  let s5 := (x 12-x 10)-(x 10-x 9)-1
  have nn5 : 0≤s5 := by dsimp [s5]; grind_linarith
  have r13 : (x 4-x 2)+1≤(x 5-x 4) := List.pairwise_iff_getElem.mp pairs 12 13 (by decide) (by decide) (by decide)
  let s13 := (x 5-x 4)-(x 4-x 2)-1
  have nn13 : 0≤s13 := by dsimp [s13]; grind_linarith
  have r22 : (x 5-x 2)+1≤(x 7-x 6) := List.pairwise_iff_getElem.mp pairs 21 22 (by decide) (by decide) (by decide)
  let s22 := (x 7-x 6)-(x 5-x 2)-1
  have nn22 : 0≤s22 := by dsimp [s22]; grind_linarith
  have r27 : (x 4-x 0)+1≤(x 6-x 1) := List.pairwise_iff_getElem.mp pairs 26 27 (by decide) (by decide) (by decide)
  let s27 := (x 6-x 1)-(x 4-x 0)-1
  have nn27 : 0≤s27 := by dsimp [s27]; grind_linarith
  have r30 : (x 10-x 8)+1≤(x 8-x 6) := List.pairwise_iff_getElem.mp pairs 29 30 (by decide) (by decide) (by decide)
  let s30 := (x 8-x 6)-(x 10-x 8)-1
  have nn30 : 0≤s30 := by dsimp [s30]; grind_linarith
  have r32 : (x 8-x 5)+1≤(x 11-x 8) := List.pairwise_iff_getElem.mp pairs 31 32 (by decide) (by decide) (by decide)
  let s32 := (x 11-x 8)-(x 8-x 5)-1
  have nn32 : 0≤s32 := by dsimp [s32]; grind_linarith
  have r43 : (x 7-x 2)+1≤(x 12-x 7) := List.pairwise_iff_getElem.mp pairs 42 43 (by decide) (by decide) (by decide)
  let s43 := (x 12-x 7)-(x 7-x 2)-1
  have nn43 : 0≤s43 := by dsimp [s43]; grind_linarith
  have r49 : (x 9-x 6)+1≤(x 7-x 0) := List.pairwise_iff_getElem.mp pairs 48 49 (by decide) (by decide) (by decide)
  let s49 := (x 7-x 0)-(x 9-x 6)-1
  have nn49 : 0≤s49 := by dsimp [s49]; grind_linarith
  have r55 : (x 11-x 5)+1≤(x 12-x 6) := List.pairwise_iff_getElem.mp pairs 54 55 (by decide) (by decide) (by decide)
  let s55 := (x 12-x 6)-(x 11-x 5)-1
  have nn55 : 0≤s55 := by dsimp [s55]; grind_linarith
  have r63 : (x 12-x 4)+1≤(x 10-x 3) := List.pairwise_iff_getElem.mp pairs 62 63 (by decide) (by decide) (by decide)
  let s63 := (x 10-x 3)-(x 12-x 4)-1
  have nn63 : 0≤s63 := by dsimp [s63]; grind_linarith
  have r67 : (x 12-x 3)+1≤(x 9-x 1) := List.pairwise_iff_getElem.mp pairs 66 67 (by decide) (by decide) (by decide)
  let s67 := (x 9-x 1)-(x 12-x 3)-1
  have nn67 : 0≤s67 := by dsimp [s67]; grind_linarith
  have r78 : (x 12-x 0)+1≤(x 13-x 12) := List.pairwise_iff_getElem.mp pairs 77 78 (by decide) (by decide) (by decide)
  let s78 := (x 13-x 12)-(x 12-x 0)-1
  have nn78 : 0≤s78 := by dsimp [s78]; grind_linarith
  have r91 : (x 13-x 0)+1≤(x 14-x 13) := List.pairwise_iff_getElem.mp pairs 90 91 (by decide) (by decide) (by decide)
  let s91 := (x 14-x 13)-(x 13-x 0)-1
  have nn91 : 0≤s91 := by dsimp [s91]; grind_linarith
  have r97 : (x 14-x 8)+1≤(x 15-x 14) := List.pairwise_iff_getElem.mp pairs 96 97 (by decide) (by decide) (by decide)
  let s97 := (x 15-x 14)-(x 14-x 8)-1
  have nn97 : 0≤s97 := by dsimp [s97]; grind_linarith
  have identity : 6*x 15=8173+1556*s4+1160*s5+219*s13+691*s22+559*s27+233*s30+236*s32+646*s43+601*s49+236*s55+997*s63+997*s67+24*s78+12*s91+6*s97 := by dsimp [s4,s5,s13,s22,s27,s30,s32,s43,s49,s55,s63,s67,s78,s91,s97]; grind
  have tight (cap : 6*x 15≤8173) : s4=0 ∧ s5=0 ∧ s13=0 ∧ s22=0 ∧ s27=0 ∧ s30=0 ∧ s32=0 ∧ s43=0 ∧ s49=0 ∧ s55=0 ∧ s63=0 ∧ s67=0 ∧ s78=0 ∧ s91=0 ∧ s97=0 := by
    clear_value s4 s5 s13 s22 s27 s30 s32 s43 s49 s55 s63 s67 s78 s91 s97
    repeat' apply And.intro
    all_goals grind_linarith
  constructor
  · clear_value s4 s5 s13 s22 s27 s30 s32 s43 s49 s55 s63 s67 s78 s91 s97; grind_linarith
  · intro cap i hi
    obtain ⟨eq4,eq5,eq13,eq22,eq27,eq30,eq32,eq43,eq49,eq55,eq63,eq67,eq78,eq91,eq97⟩ := tight cap
    dsimp [s4,s5,s13,s22,s27,s30,s32,s43,s49,s55,s63,s67,s78,s91,s97] at eq4 eq5 eq13 eq22 eq27 eq30 eq32 eq43 eq49 eq55 eq63 eq67 eq78 eq91 eq97
    have val0 : 6*x 0=0 := by grind_linarith
    have val1 : 6*x 1=124 := by grind_linarith
    have val2 : 6*x 2=158 := by grind_linarith
    have val3 : 6*x 3=216 := by grind_linarith
    have val4 : 6*x 4=268 := by grind_linarith
    have val5 : 6*x 5=384 := by grind_linarith
    have val6 : 6*x 6=398 := by grind_linarith
    have val7 : 6*x 7=630 := by grind_linarith
    have val8 : 6*x 8=733 := by grind_linarith
    have val9 : 6*x 9=1022 := by grind_linarith
    have val10 : 6*x 10=1062 := by grind_linarith
    have val11 : 6*x 11=1088 := by grind_linarith
    have val12 : 6*x 12=1108 := by grind_linarith
    have val13 : 6*x 13=2222 := by grind_linarith
    have val14 : 6*x 14=4450 := by grind_linarith
    have val15 : 6*x 15=8173 := by grind_linarith
    have sp : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
    rcases sp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [point,nums,List.getD]; grind
theorem endpoint : point (F:=Rat) 15=8173/6 ∧ Nat.gcd 8173 6=1 := by decide +kernel
#print axioms all_edges
#print axioms feasible
#print axioms unique
#print axioms endpoint
end SixEndpoint
