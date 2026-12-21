import CapPick
import CapTrace

namespace Route38
open Route7

def shelfProved (s : Shelf) := ∀ Q ∈ s, proven Q

theorem shelfAdd {Q : List Region} {s : Shelf} (h : proven Q) (rest : shelfProved s) :
    shelfProved (Q::s) := by
  intro P hp
  rcases List.mem_cons.mp hp with e|e
  · exact e.symm ▸ h
  · exact rest P e

theorem blank : shelfProved [] := by intro Q h; cases h

theorem restricted {s : Shelf} (h : shelfProved s) (I : List ℕ) : proven (select s I) := by
  intro q hq
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp hq
  unfold access at found
  cases e : s[i/32]? with
  | none => simp [e] at found
  | some L =>
    have eq : L[i%32]? = some q := by simpa [e] using found
    exact h _ (List.mem_of_getElem? e) q (List.mem_of_getElem? eq)

end Route38
