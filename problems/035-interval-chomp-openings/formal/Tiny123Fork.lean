import Tiny123Flat
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

theorem Value (a : Nat) (P : Board) (d : pop P 3 a%2=0)
    (p : P 0 ↔ P 1) (q : ¬P 2) (h : 3≤a) : pop P 0 a%2=0 := by
  rw [Gap.add _ (j:=3) (by omega) h]
  have z : pop P 0 3 = bit P 0+bit P 1+bit P 2 := by simp [pop]
  rw [z,bit0 q]
  by_cases k : P 0
  · rw [bit1 k,bit1 (p.mp k)];omega
  rw [bit0 k,bit0 (mt p.mpr k)];omega

structure Fork (a : Nat) (P : Board) : Prop where
  edge : ∀ z,z<3 ∨ a≤z → (P z ↔ z=0 ∨ z=1 ∨ z=a ∨ z=a+1)
  ev : pop P 3 a%2=0
  live : P (a-3) → ∃ i, 3≤i ∧ i<a-3 ∧ P i

theorem Fork.ok (h : 10≤a) (w : Fork a P) : Calm a P := by
  induction e : pop P 3 a using Nat.strongRecOn generalizing P with
  | ind n ih =>
    apply defend (fun _=>⟨0,by omega,(w.edge _ (by omega)).mpr (by omega)⟩)
    intro x p
    by_cases mid : 3≤x ∧ x<a
    · obtain ⟨y,l,u,q,d,t⟩:=chooseMate p mid.1 mid.2 w.ev (a-3)
      have z:=removeTwo p q d mid.1 mid.2 l u (by omega : a≤a+3)
      refine ⟨y,⟨q,by unfold D;omega⟩,ih _ (by omega : pop (duo a 3 P x y) 3 a < n)
        ⟨?_,by have :=w.ev;omega,?_⟩ rfl⟩
      · intro z b
        unfold duo cut D
        rw [w.edge z b]
        omega
      · intro v
        exact False.elim ((t (by omega) (by omega) v.1.1).elim (fun j=>v.1.2 (.inl j.symm))
          (fun j=>v.2 (.inl j.symm)))
    have k:=(w.edge x (by omega)).mp p
    obtain ⟨y,y₀⟩ : ∃ y, (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) ∨ (x=a ∧ y=a+1) ∨ (x=a+1 ∧ y=a) := by
      rcases k with rfl|rfl|rfl|rfl
      · exact ⟨1,by omega⟩
      · exact ⟨0,by omega⟩
      · exact ⟨_,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
      exact ⟨_,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩
    refine ⟨y,⟨(w.edge _ (by omega)).mpr (by omega),by unfold D;omega⟩,flat ?_ ?_
      (Value _ _ ?_ ?_ ?_ (by omega))⟩
    · intro d
      obtain ⟨i,l,r,z⟩:=w.live d.1.1
      exact ⟨i,r,⟨z,by unfold D;omega⟩,by unfold D;omega⟩
    · intro z e
      apply Nat.lt_of_not_ge
      intro v
      unfold duo cut D at e
      rw [w.edge z (.inr v)] at e
      omega
    · rw [popEq (Q:=P)]
      · exact w.ev
      intro t l r
      exact ⟨fun q=>q.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
    · unfold duo cut D
      rw [w.edge _ (by omega),w.edge _ (by omega)]
      omega
    · unfold duo cut D
      rw [w.edge _ (by omega)]
      omega

theorem closedFork (h : 10≤a) (e : a%2=0)
    (f : ∀ z,P z ↔ z≤a+1 ∧ z≠2 ∧ z≠a-1) : Calm a P := by
  refine Fork.ok h ⟨fun z g=>by rw [f];omega,?_,fun _=>⟨3,by omega,by omega,(f _).mpr (by omega)⟩⟩
  rw [Gap.add _ (j:=a-1) (by omega) (by omega),popfull (by intro z l u;rw [f];omega),
      pop0 (by intro z l u;rw [f];omega)]
  omega

#print axioms closedFork
end
end Interval.Tiny

