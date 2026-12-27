module

public import Extension

@[expose] public section

namespace ContactTest
open Zebra Thin

/-- A seed on a 10 by 13 board. Adjacent visits are taken in the listed
    order, including the wrap only in the closed test. -/
def loop (i : Fin 14) : Cell 10 13 :=
  let v : Array (Cell 10 13) := #[(3,0),(6,4),(3,8),(6,12),(2,9),(6,6),(2,3),
    (6,0),(3,4),(7,1),(4,5),(7,9),(3,6),(7,3)]
  v[i.val]'i.isLt

def short (i : Fin 9) : Cell 10 13 :=
  loop ⟨(i.val+6)%14,by omega⟩

theorem literal :
    (IsPath (Leap 3) loop ∧ Closes (Leap 3) loop) ∧
    (Boundary 3 0 (3,0) (7,3) ∧ Boundary 3 1 (6,0) (2,3)) ∧
    (Link true loop (3,0) (7,3) ∧ Link true loop (6,0) (2,3)) ∧
    ¬Link false loop (3,0) (7,3) ∧
    IsPath (Leap 3) short ∧ Link false short (3,0) (7,3) ∧ Link false short (6,0) (2,3) := by
  unfold IsPath Function.Injective Closes Leap Gap Boundary Band family Link
  repeat' apply And.intro
  all_goals decide +kernel

/-- Appending the first cell does not create a 15th visit, even though
    all fourteen consecutive displacements remain legal. -/
def repeated (i : Fin 15) := loop ⟨i.val%14,by omega⟩

theorem repeat_rejected :
    (∀ i j : Fin 15, j.val=i.val+1 → Leap 3 (repeated i) (repeated j)) ∧
    ¬ IsPath (Leap 3) repeated := by
  constructor
  · unfold Leap Gap
    decide +kernel
  intro h
  have e : (0:Fin 15)=14 := h.1 (show repeated 0=repeated 14 by decide +kernel)
  exact (by decide : (0:Fin 15)≠14) e

/-- The selected contact at closure works, even though it was not
    available at all in the corresponding open list. -/
theorem add_cycle :
    ∃ g : Fin 238 → Cell 10 41, IsPath (Leap 3) g ∧ Closes (Leap 3) g ∧
      Link true g (3,0) (7,3) ∧ Link true g (6,0) (2,3) := by
  obtain ⟨⟨p,h⟩,⟨a,b⟩,⟨l,r⟩,_⟩ := literal
  obtain ⟨g,P,c,_,_,_,_,L,R⟩ := extend (r:=3) (f:=loop) (t:=28) (by decide)
    p (fun _ => h) a l b r 2 rfl
  exact ⟨g,P,c rfl,L,R⟩

/-- Here the old first and last squares both belong to replaced edges. -/
theorem add_path :
    ∃ g : Fin 233 → Cell 10 41, IsPath (Leap 3) g ∧ g 0=(2,31) ∧ g 232=(3,28) ∧
      Link false g (3,0) (7,3) ∧ Link false g (6,0) (2,3) := by
  obtain ⟨_,⟨a,b⟩,_,_,p,l,r⟩ := literal
  obtain ⟨g,P,_,⟨j,_,first,last,read⟩,_,_,_,L,R⟩ :=
    extend (r:=3) (f:=short) (t:=28) (by decide) p (by simp) a l b r 2 rfl
  have h₀ : j 0=0 := Fin.ext (first 0 rfl)
  have h₈ : j 8=232 := Fin.ext (Nat.succ.inj (last rfl 8 rfl))
  refine ⟨g,P,?_,?_,L,R⟩
  · have s := read 0
    rw [h₀] at s
    exact coords_inj (s.trans (by decide +kernel))
  have s := read 8
  rw [h₈] at s
  exact coords_inj (s.trans (by decide +kernel))

end ContactTest
