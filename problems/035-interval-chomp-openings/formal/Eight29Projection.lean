import Eight29Join
import Eight29Fits
namespace Eight29
open Interval
set_option maxHeartbeats 0

variable {x y d:Nat} {P:Board} {v:Word}

theorem Fits.earlier (h:Fits x P v) (ly:y<x) :
    Fits y (cut 29 8 P y) (project (x-y) v) := by
  have lift : ∀ z, opt y (project (x-y) v) z ↔ opt x v z ∧ ¬D 29 8 y z := by
    intro z
    unfold opt project
    rw [show z-y-(x-y)=z-x by omega]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [show z-y<x-y ↔ z<x by omega]
    have eq:z<y ∨ gap (z-y) ↔ ¬D 29 8 y z := by unfold D gap; omega
    rw [←eq]
    by_cases a:z<y
    · simp [a,show z<x by omega]
    · simp only [a,false_or,and_comm]
  constructor
  · intro z j f r b
    refine ⟨h.down z j f r b.1,?_⟩
    intro k;apply b.2;unfold D at *;omega
  · intro z p
    have a:=h.keep z p.1
    exact ⟨a.1,(lift z).mpr ⟨a.2,p.2⟩⟩
  · intro z f a t
    have b:=(lift z).mp a
    obtain ⟨j,l,g,w,k⟩:=h.gone z f b.1 (fun p=>t ⟨p,b.2⟩)
    exact ⟨j,l,g,fun s=>w s.1,k⟩

end Eight29
