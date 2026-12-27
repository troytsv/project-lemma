import CrestPassShearClear
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear
variable (s : Bounds a c k m) (h : Pad a c k m i j P)
include s h

theorem Pad.equal (p:P x) (l:3*a<x) (u:x<4*a)
    (fact : (∀ z,P z→4*a<z→D a c x z) ∨
      ((x≤3*a+m ∨ 3*a+k<x) ∧ (∀ z,P z→4*a<z→¬D a c x z))) : Answer a c P x (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  let R:=duo a c P x (4*a)
  have g:=h.layer s
  have q:P (4*a):=by rw [show 4*a=3*a+a by omega,h.q _ (by omega)];omega
  have d : Narrow.even a R:=Narrow.two l (by omega) (by omega) (by omega) p q (by omega) g.h c
  have f:=CrestPass.kept s.toSize h.f (x:=x) (y:=4*a) (by omega) (by omega)
  have q0:R (3*a):=⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have same:R (4*a) ↔ R (3*a+(k+m)):=
    iff_of_false (fun p=>p.2 (.inl rfl)) (fun p=>((h.q _ (by omega)).mp p.1.1).2.2.2 rfl)
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  rcases fact with w|⟨b,w⟩
  · apply Narrow.bare (P:=R) s f q0 (fun z p=>Nat.le_of_not_gt fun l=>p.1.2 (w _ p.1.1 l))
      (.inr (by rw [Nat.add_assoc];exact same)) d
    exact maxTwo (i:=x-3*a) (j:=x-3*a) (by
      intro z l u p;apply Classical.byContradiction;intro d
      exact p ⟨⟨g.mid _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  apply paired (P:=R) s f q0 (fun p=>((h.q _ (by omega)).mp p.1.1).1 rfl)
    (fun z l u=>⟨⟨g.mid _ l u,by unfold D;omega⟩,by unfold D;omega⟩)
    (fun z p l=>g.cap _ p.1.1 l) d _ same (by intro p;have :=h.top _ p.1.1 (by omega);omega)
  rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];exact and_iff_left_of_imp (fun p=>by have :=w _ p (by omega);unfold D at this;unfold Gone D;omega))]
  exact g.ev

theorem Pad.upper (p:P x) (l:3*a<x) (u:x≤4*a)
    (skip : x=4*a-2 → 2<i → ¬P (5*a-2)) : ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  by_cases e:x=4*a
  · subst x
    exact ((h.equal s ((h.layer s).mid (m+1) (by omega) (by omega)) (by omega) (by omega)
      (.inl (by intro z p l;have :=h.top _ p l;unfold D;omega))).flip (by unfold D;omega)).reject
  by_cases v:x≤3*a+j
  · exact (h.equal s p l (by omega)
      (.inr ⟨by omega,by intro z p l;have :=h.top _ p l;unfold D;omega⟩)).reject
  by_cases v:x≤3*a+(m-2)
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases b:t%2=0
    · exact (h.clear s (t:=t) (y:=m) (by omega) (by omega) (.inl ⟨rfl,b,rfl⟩)).reject
    exact (h.clear s (t:=t+1) (y:=k+(t+1)) (by omega) (by omega) (.inr (.inr (by omega)))).reject
  by_cases v:x≤3*a+k+(j+1)
  · exact (h.equal s p l (by omega)
      (.inl (by intro z p l;have :=h.top _ p l;unfold D;omega))).reject
  have d:x≠4*a-1:=by intro b;rw [show x=3*a+(k+m) by omega,h.q _ (by omega)] at p;omega
  by_cases g:x=4*a-2
  · subst x
    by_cases w:i=2
    · exact (h.corner s w).reject
    exact (h.equal s p l (by omega) (.inr ⟨by omega,by
      intro z p l;have :=h.top _ p l
      have b:z≠5*a-2:=by intro e;subst z;exact skip rfl (by omega) p
      unfold D;omega⟩)).reject
  rw [show x=3*a+(k+(x-(3*a+k))) by omega]
  exact (h.clear s (t:=x-(3*a+k)) (y:=m) (by omega) (by omega) (.inr (.inl ⟨rfl,rfl⟩))).reject

#print axioms Pad.upper

end Shear
end
end Screen.DuoPass.FifthHigh
