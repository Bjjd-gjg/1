import Threshold

namespace EightMark
open RulerLP RulerCover

structure Record where
  value : Order
  checked : shortIntegral value

def orderKey (o : Order) : Nat := o.foldl (fun z p => z*64+p.1*8+p.2) 0

abbrev Book := Std.TreeMap Nat Record

def insertRecord (book : Book) (entry : Record) : Book :=
  book.insert (orderKey entry.value) entry

def containsChecked (book : Book) (o : Order) : Bool :=
  match book.get? (orderKey o) with
  | some entry => entry.value == o
  | none => false

theorem checked_of_contains (book : Book) (o : Order) (h : containsChecked book o = true) :
    shortIntegral o := by
  unfold containsChecked at h
  split at h
  · rename_i entry _
    have eq : entry.value = o := by simpa using h
    subst o
    exact @Record.checked entry
  · contradiction

def coversAll (book : Book) := (search [0] 7).all fun m => containsChecked book (order m).toArray

theorem complete_of_covers (book : Book) (h : coversAll book = true) : bookComplete := by
  intro m hm
  exact checked_of_contains book _ ((List.all_eq_true.mp h) m hm)

end EightMark
