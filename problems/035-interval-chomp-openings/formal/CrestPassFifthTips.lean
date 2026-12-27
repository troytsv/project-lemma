import CrestPassFifthSolo
import CrestPassFifthLock
import CrestPassFifthFlag
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000

open Current.Wide.Arch.CrestPass

theorem endpoint (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (h : Desk a c b P) (d : b≤1)
    (t : XEven a m P ∨ Flag a k P) : ¬goodAt a c off P (4*a+b) := by
  have :=s.sum;have :=s.offset
  obtain ⟨i,g,v⟩ : ∃ i, (i=2 ∨ i=3 ∨ i=m+1) ∧
      ((i=m+1 ∧ XEven a m P) ∨ (i≤3 ∧ pop P (4*a+k+i+1) (5*a)%2=0)) := by
    rcases t with x|f
    · exact ⟨m+1,by omega,.inl ⟨rfl,x⟩⟩
    by_cases z : pop P (4*a+k+3) (5*a)%2=0
    · exact ⟨2,by omega,.inr ⟨by omega,z⟩⟩
    have q:=f.resolve_right z
    rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
      popSingle (by omega) (by omega) q (by intro i z w _;omega)] at z
    exact ⟨3,by omega,.inr ⟨by omega,by rw [show 4*a+k+3+1=4*a+k+4 by omega];omega⟩⟩
  let R:=duo a c P (4*a+b) (3*a+i)
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun y l u=>h.f.haveAt _ l (by omega)⟩
  have q (t) (u : t<a) : R (3*a+t) ↔ t≠i := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  have top (t) : R (4*a+t) → t<a ∧ ((i=m+1 ∧ 2≤t ∧ t≤m) ∨ (i≤3 ∧ k+i<t)) ∧ 3≤t := by
    intro u
    have p:=u.1.1
    have :=h.stop _ p
    have d₁:=u.2;have d₂:=u.1.2
    have r : t<3 → t=b := fun l=>(h.small t l).mp p
    unfold D at d₁ d₂
    omega
  have even : pop R (4*a) (5*a)%2=0 := by
    rcases v with ⟨j,u⟩|⟨j,u⟩
    · rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
          Rim.popAdd _ (l:=4*a+3) (j:=4*a+m+1) (by omega) (by omega)]
      rw [pop0 (by
          intro y l r p
          obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
          have :=top t p;omega),
        pop0 (l:=4*a+m+1) (by
          intro y l r p
          obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
          have :=top t p;omega)]
      rw [popEq (Q:=P) (l:=4*a+3) (by
        intro y l r;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
      simpa only [Nat.zero_add,Nat.add_zero,XEven] using u
    rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
      pop0 (by
        intro y l r p
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
        have :=top t p;omega)]
    rw [popEq (Q:=P) (l:=4*a+k+i+1) (by
      intro y l r;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    simpa only [Nat.zero_add] using u
  have p : Solo a c k m i R := ⟨kept s f (by omega) (by omega),g,q,
    fun t p=>⟨(top t p).1,(top t p).2.1⟩,even⟩
  exact (show Answer a c P (4*a+b) (3*a+i) from ⟨(h.small _ (by omega)).mpr rfl,
    ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,p.loss s e l w⟩).reject

#print axioms endpoint

end
end Screen.DuoPass.FifthHigh
