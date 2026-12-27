import CrestPassShearEven
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear

def Odd (a c k m:Nat):Prop:=∀ {P:Board}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) → P (3*a+2) →
  (∀ t,m<t → t≤k → P (3*a+t)) → P (4*a) → (∀ t,m-1≤t → t≤m → ¬P (3*a+(k+t))) →
  (∀ y,P y → 4*a<y → 4*a+k<y ∧ y<5*a-2) → hs a P%2=0 → ys a k P%2=1 → Loss a c off P

variable (s : Bounds a c k m) (h : Pad a c k m i j P)
include s h

theorem Pad.exception (d:Odd a c k m) (w:2<i) (b:P (5*a-2)) : ¬goodAt a c off P (4*a-2):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  have g:=h.layer s
  let x:=4*a-2
  have xx:x=4*a-2:=rfl
  obtain ⟨y,u,v,middle,p,r⟩:∃ y,3*a+2<y ∧ y<x ∧ (y≤3*a+m ∨ 3*a+k<y) ∧ P y ∧
      ((∀ z,P z→4*a<z→z<5*a-2→¬D a c y z) ∨
       (∀ z,4*a<z→(P z ∧ ¬D a c x z ∧ ¬D a c y z ↔ z=4*a+k+5))):=by
    by_cases a₁:i≠3
    · exact ⟨3*a+3,by omega,by omega,by omega,(h.q _ (by omega)).mpr (by omega),
        .inl (by intro z p l u;have :=h.top _ p l;unfold D;omega)⟩
    by_cases a₂:j≠4
    · exact ⟨3*a+4,by omega,by omega,by omega,(h.q _ (by omega)).mpr (by omega),
        .inl (by intro z p l u;have :=h.top _ p l;unfold D;omega)⟩
    by_cases a₃:P (4*a+k+5)
    · refine ⟨3*a+(k+6),by omega,by omega,by omega,(h.q _ (by omega)).mpr (by omega),.inr ?_⟩
      intro z l;unfold D;constructor
      · intro q;have :=h.top _ q.1 l;omega
      rintro rfl;exact ⟨a₃,by omega⟩
    refine ⟨3*a+5,by omega,by omega,by omega,(h.q _ (by omega)).mpr (by omega),.inl ?_⟩
    intro z p l u;have :=h.top _ p l
    have e:z≠4*a+k+5:=by rintro rfl;exact a₃ p
    unfold D;omega
  let R:=duo a c P x y
  have keep(z)(l:3*a≤z)(u:z≤4*a)(q:P z)(e:z≠x)(f:z≠y):R z:=
    ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩
  rintro ⟨p₀,z⟩
  refine (Interval.recursion.mp z).2 ⟨y,⟨p,by unfold D;omega⟩,
    d (P:=R) (CrestPass.kept s.toSize h.f (by omega) (by omega))
      (keep _ (by omega) (by omega) g.q0 (by omega) (by omega))
      (fun p=>((h.q _ (by omega)).mp p.1.1).1 rfl)
      (keep _ (by omega) (by omega) ((h.q _ (by omega)).mpr (by omega)) (by omega) (by omega))
      (fun t l u=>keep _ (by omega) (by omega) (g.mid _ l u) (by omega) (by omega))
      (keep _ (by omega) (by omega) (by rw [show 4*a=3*a+a by omega,h.q _ (by omega)];omega)
        (by omega) (by omega)) ?_ ?_ ?_ ?_⟩
  · intro t l u p;have :=(h.q _ (by omega)).mp p.1.1;have w:=p.1.2;unfold D at w;omega
  · intro z q l;have :=h.top _ q.1.1 l;have w:=q.1.2;unfold D at w;omega
  · exact Narrow.two (by omega) (by omega) (by omega) (by omega) p₀ p (by omega) g.h c
  unfold ys
  rcases r with r|r
  · have t:=popDrop (P:=P) (Q:=R) (by omega:4*a+k+1≤5*a-2) (by omega:5*a-2<5*a) b (by
      intro z l u
      constructor
      · intro p;exact ⟨p.1.1,by have :=p.1.2;unfold D at this;omega⟩
      rintro ⟨p,e⟩;have :=h.top _ p (by omega)
      exact ⟨⟨p,by unfold D;omega⟩,r _ p (by omega) (by omega)⟩)
    have :=g.ev;omega
  rw [popSingle (x:=4*a+k+5) (by omega) (by omega) (by
    unfold R duo cut;rw [and_assoc];exact (r _ (by omega)).mpr rfl) (by
      intro z l u p;exact (r _ (by omega)).mp ⟨p.1.1,p.1.2,p.2⟩)]

theorem Pad.loss (d:Odd a c k m) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases b:x≤3*a
    · exact h.low s b ⟨p,z⟩
    by_cases v:x≤4*a
    · apply h.upper s p (by omega) v _ ⟨p,z⟩
      intro l u e;subst x;exact h.exception s d u e ⟨p,z⟩
    have g:=h.layer s
    obtain ⟨y,q,f,w⟩:=g.above s (by omega) p
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (g.cap x p (by omega)).2
    refine (Interval.recursion.mp z).2 ⟨y,q,ih _ (n ▸ dec)
      ⟨h.l,h.u,h.il,h.iu,f.f,fun z l=>(w _ (by omega)).trans (h.q _ l),
        fun z p l=>h.top _ p.1.1 l,?_⟩ rfl⟩
    have e:=f.ev
    rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),pop0
      (by intro z l u p;have :=h.top _ p.1.1 (by omega);omega),Nat.zero_add,
      Rim.popAdd _ (j:=5*a-1) (by omega) (by omega),
      pop0 (l:=5*a-1) (by intro z l u p;have :=h.top _ p.1.1 (by omega);omega),Nat.add_zero] at e
    exact e

#print axioms Pad.loss

end Shear
end
end Screen.DuoPass.FifthHigh
