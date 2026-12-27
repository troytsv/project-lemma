import EightHeadNextSpec
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

theorem inert (lo:31≤a) (l:a≤x) : Fedge a (cut a 8 P x) ↔ Fedge a P := by
  unfold Fedge
  rw [cPop (by omega) (by omega)]
  simp only [cut,D,show x≠a-6 by omega,show x≠a-8 by omega,show x≠a-7 by omega,
    show ¬x+a≤a-6 by omega,show ¬x+a≤a-8 by omega,show ¬x+a≤a-7 by omega,
    show ¬x+2*a≤a-6 by omega,show ¬x+2*a≤a-8 by omega,show ¬x+2*a≤a-7 by omega,
    false_or,false_and,not_false_eq_true,and_true]

def Shelf (a:Nat) (P:Board) : Prop := ∀ z,P z → z<a+(a-7) ∨ 2*a≤z ∧ z<2*a+6

theorem findGround (lo:31≤a) (f:Closed a P) (cap:Shelf a P)
    (e:pop P 0 a%2=1) (q:¬Fedge a P) :
    ∃ x,P x ∧ x<a ∧ ¬Fedge a (cut a 8 P x) ∧ ∀ z,cut a 8 P x z→z<a := by
  by_cases b:P 0
  · refine ⟨0,b,by omega,?_,?_⟩
    · unfold Fedge at *
      rw [cPop (by omega) (by omega)]
      exact fun h=>q ⟨h.1,h.2.imp (fun v=>v.1) (by
        rw [show cut a 8 P 0 (a-8) ↔ P (a-8) from and_iff_left (by unfold D;omega),
          show cut a 8 P 0 (a-7) ↔ P (a-7) from and_iff_left (by unfold D;omega)]
        exact id)⟩
    intro z p;have :=cap z p.1;have d:=p.2;unfold D at d;omega
  have low (z) (p:P z):z<a:=by
    by_cases h:z<a
    · exact h
    exact False.elim (b (f.2.2 z p 0 (.inl (by omega)) (by have :=cap z p;unfold D;omega)))
  have p:∃ x,P x ∧ pop (cut a 8 P x) (a-8) (a-2)%2=0:=by
    by_cases u:pop P (a-8) (a-2)%2=1
    · obtain ⟨x,l,r,p⟩:=popPoint (by omega:pop P (a-8) (a-2)≠0)
      exact ⟨x,p,by have :=dPop (a:=a) (c:=8) (by omega) l r p;omega⟩
    have z:∃ x,P x ∧ (x<a-8 ∨ a-2≤x):=by
      apply Classical.byContradiction
      intro d
      rw [Rim.popAdd _ (j:=a-8) (by omega) (by omega),
        pop0 (by intro z _ i p;exact d ⟨z,p,.inl i⟩),
        Rim.popAdd _ (j:=a-2) (by omega) (by omega),
        pop0 (l:=a-2) (by intro z l _ p;exact d ⟨z,p,.inr l⟩)] at e
      omega
    obtain ⟨x,w,v⟩:=z
    exact ⟨_,w,by rw [cPop (by omega) (by omega)];omega⟩
  obtain ⟨x,w,v⟩:=p
  exact ⟨_,w,low _ w,fun h=>by have :=h.1;omega,fun _ p=>low _ p.1⟩

theorem shelf (lo:31≤a) (f:Closed a P) (cap:Shelf a P) :
    Loss a 8 (Fedge a) P ↔ ¬Fedge a P ∧ pop P 0 a%2=0 ∧
      pop P a (2*a)%2=0 ∧ pop P (2*a) (2*a+6)%2=0 := by
  induction e:count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p:P x) := ih _ (e ▸ dropSize a 8 p (3*a) (by have :=cap _ p;omega))
      (P:=cut a 8 P x) (f.cutAt (Nat.zero_le x)) (fun z w=>cap z w.1) rfl
    rw [recursion]
    constructor
    · rintro ⟨q,no⟩
      have even:pop P 0 a%2=0 := by
        by_cases g:pop P 0 a%2=0
        · exact g
        obtain ⟨x,p,r,t,u⟩:=findGround lo f cap (by omega) q
        have :=dPop (a:=a) (c:=8) (l:=0) (by omega) (by omega) r p
        exact False.elim (no ⟨_,p,(step x p).mpr ⟨t,by omega,by
          rw [pop0 (by intro z i j d;have :=u z d;omega)],by rw [pop0 (by intro z i j d;have :=u z d;omega)]⟩⟩)
      have left:pop P a (2*a)%2=0:=by
        by_cases b:pop P a (2*a)%2=0
        · exact b
        obtain ⟨x,p,l,t⟩ : ∃ x,P x ∧ a≤x ∧ x<a+(a-7) ∧
            ∀ z,2*a≤z→z<2*a+6→¬cut a 8 P x z:=by
          by_cases u:P a
          · exact ⟨_,u,by omega,by omega,by intro z i j w;have :=w.2;unfold D at this;omega⟩
          obtain ⟨x,i,j,d⟩:=popPoint (by omega:pop P a (2*a)≠0)
          exact ⟨x,d,i,by have :=cap x d;omega,
            fun z l t p=>u (f.2.2 z p.1 a (.inr (by omega)) (by unfold D;omega))⟩
        have :=dPop (a:=a) (c:=8) (by omega) l (by have :=t.1;omega:x<2*a) p
        exact False.elim (no ⟨_,p,(step x p).mpr ⟨mt (inert lo l).mp q,
          by rw [cPop (by omega) (by omega)];exact even,by omega,by rw [pop0 t.2]⟩⟩)
      refine ⟨q,even,left,?_⟩
      by_cases h:pop P (2*a) (2*a+6)%2=0
      · exact h
      obtain ⟨x,i,j,p⟩:=popPoint (by omega:pop P (2*a) (2*a+6)≠0)
      have :=dPop (a:=a) (c:=8) (by omega) i j p
      exact False.elim (no ⟨_,p,(step x p).mpr ⟨mt (inert lo (by omega)).mp q,
        by rw [cPop (by omega) (by omega)];exact even,
        by rw [cPop (by omega) (by omega)];exact left,by omega⟩⟩)
    rintro ⟨q,g,b,c⟩
    refine ⟨q,?_⟩
    rintro ⟨x,p,v⟩
    obtain ⟨_,r,t,w⟩:=(step x p).mp v
    by_cases h:x<a
    · have :=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) h p;omega
    by_cases d:x<2*a
    · have :=dPop (a:=a) (c:=8) (by omega) (by omega:a≤x) d p;omega
    have :=cap x p
    have :=dPop (a:=a) (c:=8) (by omega) (by omega:2*a≤x) (by omega:x<2*a+6) p;omega

theorem nest (lo:31≤a) (f:Closed a P) (cap:∀ z,P z→z<a+(a-7)) :
    Loss a 8 (Fedge a) P ↔ ¬Fedge a P ∧ pop P 0 a%2=0 ∧ pop P a (2*a)%2=0 := by
  rw [shelf lo f (fun z p=>.inl (cap z p)),
    pop0 (l:=2*a) (by intro z i j p;have :=cap z p;omega)]
  simp

#print axioms nest
end
end Interval.Eight.Next
