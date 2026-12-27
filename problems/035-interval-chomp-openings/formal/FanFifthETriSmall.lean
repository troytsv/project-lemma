import FanFifthETriArc
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead

theorem Tri.early (s:Bounds a c k m) (p:Tri a c k m P)
    (l:4*a+3≤x) (u:x≤4*a+(m-4)) (q:P x) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  obtain ⟨j,r,v,b,w⟩ : ∃ j,5≤j ∧ j≤m-3 ∧ x<4*a+j ∧ j%2=1 := by
    exact ⟨m-3,by omega,by omega,by omega,by omega⟩
  let T:=duo a c P x (3*a+j)
  refine Answer.reject (y:=3*a+j) ⟨q,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    FifthHigh.Shear.Gaps.win (P:=T) s (j:=j) ⟨by omega,v,holdDuo s p.f (by omega) (by omega),?_,?_,?_,?_⟩⟩
  · intro i g;unfold T;rw [duo_eq,p.q i g];unfold Gone D;omega
  · intro z q l
    have d:=q.2;unfold D at d
    by_cases z':z<4*a+j
    · exact .inl z'
    have :=(p.cap _ (by omega)).mp q.1.1;omega
  · have d:=popDrop (Q:=T) (by omega:4*a+1≤x) b q (by
      intro z l u;unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have e:=popDrop (P:=fun _=>True) (Q:=P) (by omega:4*a+1≤4*a+2) (by omega:4*a+2<4*a+j)
       trivial (by
         intro z l u;rw [true_and]
         by_cases t:z=4*a+2
         · subst z;exact iff_of_false p.two (fun e=>e rfl)
         by_cases t:z=4*a+1
         · subst z;exact iff_of_true p.tip (by omega)
         exact iff_of_true (p.xpos _ (by omega) (by omega)) (by omega))
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at e
    omega
  rw [popfull (by
    intro z l u
    exact ⟨⟨(p.cap _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

#print axioms Tri.early
end
end Screen.DuoPass.FanFifth
