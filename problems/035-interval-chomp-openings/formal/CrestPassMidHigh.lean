import CrestPassMidLane
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

theorem counter (s:Bounds a c k m) (d:ForkLaw a c k m) (h:Final.Lane a c m P)
    (l:4*a+m≤x) (u:x<5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rintro ⟨p,w⟩
  let R:=cut a c P x
  let T:=duo a c P x (5*a)
  have g:R (5*a):=⟨h.full _ (by omega) (by omega),by unfold D;omega⟩
  have low:¬goodAt a c off T (4*a-1):=by
    rintro ⟨q,t⟩
    have eq:cut a c R (4*a-1)=cut a c T (4*a-1):=by
      funext z;apply propext
      refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
      have b:=p.2;have v:=p.1.2;have :=h.top _ p.1.1;unfold D at b v ⊢;omega
    exact (Interval.recursion.mp w).2 ⟨_,q.1,show Loss a c off (cut a c R (4*a-1)) by rwa [eq]⟩
  exact (Interval.recursion.mp w).2 ⟨_,g,((finalDesk s h l u).2 low).loss s d⟩

theorem high (s:Bounds a c k m) (d:ForkLaw a c k m) : Final.High a c m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  intro P h x l u
  by_cases b : x<5*a
  · exact counter s d h l b
  have t:=finalDesk s h (x:=4*a+m) (by omega) (by omega)
  have e:=screenLast s t.1.toLand (fun z v w=>
    ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  rw [show x=5*a by omega]
  have ans:Answer a c P (4*a+m) (5*a):=⟨h.full _ (by omega) (by omega),
    ⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,(t.2 e).loss s d⟩
  exact (ans.flip (by unfold D;omega)).reject

theorem guards (s:Bounds a c k m) (d:ForkLaw a c k m) : Final.Early a c m ∧ Final.High a c m :=
  ⟨early s d,high s d⟩

#print axioms high
#print axioms guards

end
end Screen.DuoPass.Middle
