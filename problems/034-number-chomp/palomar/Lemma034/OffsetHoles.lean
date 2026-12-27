module

public import Lemma034.OffsetFree

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

def engaged (R : Pool) : Pool := fun i => R i ∧ ∃ j, R j ∧ ¬R (i+j)

def quiet (R : Pool) (m : Nat) : Pool := fun i => i<m ∧ R i ∧ i≠0 ∧ ¬engaged R i

namespace Base
variable (w : Base S R m d h)
include w

theorem busy (t : engaged R i) : first R h i := by
  obtain ⟨a,j,v,l⟩ := t
  refine ⟨a,?_,w.short _ _ a v l⟩
  exact Nat.pos_of_ne_zero fun e => l (by rwa [e,Nat.zero_add])

theorem pf : PF S i ↔ quiet R m i ∨ shift m (fun a => ¬R a) i := by
  constructor
  · intro p
    by_cases l : i<m
    · left
      have u : R i := (w.atOffset i).mp (by rw [Nat.add_comm]; exact p.2 _ w.numerical.basic)
      refine ⟨l,u,fun e => p.1 (e ▸ w.numerical.zero),?_⟩
      rintro ⟨_,j,z,t⟩
      have s := w.two
      have x := p.2 (m+j) ⟨(w.atOffset _).mpr z,by omega⟩
      exact t ((w.atOffset _).mp (by rwa [show m+(i+j)=i+(m+j) by omega]))
    exact .inr ⟨i-m,fun a => p.1 (by
      have y := (w.atOffset _).mpr a
      rwa [show m+(i-m)=i by omega] at y),by omega⟩
  rintro (⟨l,u,z,t⟩ | ⟨j,z,rfl⟩)
  · refine ⟨fun a => Nat.not_le_of_gt l (w.numerical.least ⟨a,z⟩),?_⟩
    intro y v
    obtain ⟨j,p,rfl⟩ := w.lower v
    rw [show i+(m+j)=m+(i+j) by omega]
    exact (w.atOffset _).mpr (Classical.byContradiction (fun b => t ⟨u,j,p,b⟩))
  refine ⟨fun a => z ((w.atOffset _).mp a),?_⟩
  intro y v
  have := w.pad
  have := w.numerical.least v
  exact w.tail _ (by omega)

theorem incident : engaged R p ↔ first R h p ∧ ∃ i, target R i ∧ link R p i := by
  constructor
  · intro u
    obtain ⟨q,j,t⟩ := u.2
    exact ⟨w.busy u,p+q,⟨⟨p,q,u.1,j,rfl⟩,t⟩,q,j,rfl⟩
  rintro ⟨a,_,t,q,j,rfl⟩
  exact ⟨a.1,q,j,t.2⟩

end Base
end Chomp.Band
