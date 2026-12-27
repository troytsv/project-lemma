import FanFifthAClip
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends
namespace Window
variable (s : Bounds a c k m) (h : East a c m P)
include s h

theorem East.desk (l:4*a+(m-1)≤x) (u:x<5*a) (p:P x) :
    Outer a c k m x (duo a c P x (5*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let T:=duo a c P x (5*a)
  have u':x≤5*a-2 := by
    have : x≠5*a-1:=fun e=>h.empty (e ▸ p)
    omega
  have cap(z)(q:T z) : z≤5*a+1 := by
    have :=h.top _ q.1.1
    have v:=q.1.2;unfold D at v;omega
  have low(z)(l:z<4*a+(m-1))(p:P z):T z:=⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  have high(z)(l:4*a+m≤z)(u:z<5*a) : T z ↔ z<5*a-1 ∧ z≠x := by
    unfold T;rw [duo_eq];unfold Gone D
    constructor
    · rintro ⟨q,w⟩
      have : z≠5*a-1:=fun e=>h.empty (e ▸ q)
      omega
    intro w;exact ⟨h.full _ (by omega) (by omega) (by omega),by omega⟩
  have free:=Middle.budget s (P:=T) (x:=x)
    (fun z l u d=>(high _ (by omega) (by omega)).mpr ⟨by omega,d⟩)
  change Outer a c k m x T
  refine ⟨⟨⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>low _ (by omega) (h.f.haveAt _ l u)⟩,
    fun z p l=>False.elim (by have :=cap z p;omega)⟩,low _ (by omega) h.x,
    fun p=>h.two p.1.1,⟨⟨h.full _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,
    fun p=>p.2 (.inl rfl),cap,?_,by omega⟩,?_,high⟩
  · have :=popDrop (Q:=T) (by omega:4*a+3≤x) u p (by
      intro z l u;unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=h.count s;omega
  unfold Middle.left
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,low _ (by omega)⟩)]
  exact h.prefix s

theorem East.high (d:Corner a c k m) (l:4*a+(m-1)≤x) (u:x<5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rintro ⟨p,r⟩
  let R:=cut a c P x
  let T:=duo a c P x (5*a)
  have g:R (5*a):=⟨h.full _ (by omega) (by omega) (by omega),by unfold D;omega⟩
  have awake:¬goodAt a c off T (4*a-1):=by
    rintro ⟨q,t⟩
    have eq:cut a c R (4*a-1)=cut a c T (4*a-1):=by
      funext z;apply propext
      refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
      have b:=p.2;have :=h.top _ p.1.1;unfold D at b ⊢;omega
    exact (Interval.recursion.mp r).2 ⟨_,q.1,show Loss a c off (cut a c R (4*a-1)) by rwa [eq]⟩
  exact (Interval.recursion.mp r).2 ⟨_,g,(h.desk s l u p).loss s d awake⟩

theorem East.b0 (d:Corner a c k m) : ¬goodAt a c off P (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p:=h.full (4*a+m) (by omega) (by omega) (by omega)
  have de:=h.desk s (by omega) (by omega) p
  have e:=screenLast s de.toLand (fun z v w=>
    ⟨⟨h.full _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  have ans:Answer a c P (4*a+m) (5*a):=⟨p,
    ⟨h.full _ (by omega) (by omega) (by omega),by unfold D;omega⟩,de.loss s d e⟩
  exact (ans.flip (by unfold D;omega)).reject
#print axioms East.high
end Window
end Ends
end
end Screen.DuoPass.FanFifth
