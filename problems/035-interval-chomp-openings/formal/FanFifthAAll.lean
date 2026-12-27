import FanFifthAHigh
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
theorem East.loss (s:Bounds a c k m) (d:Corner a c k m) (h:East a c m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction t : pop P (4*a+3) (4*a+(m-2)) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    have z:=h.top x p
    by_cases u:x<4*a
    · exact (h.draw s).front s (forkLaw s) x u ⟨p,r⟩
    by_cases e:x=4*a
    · subst x;exact (h.ends s).reject ⟨p,r⟩
    by_cases e:x=6*a-2
    · subst x;exact ((h.ends s).flip (by unfold D;omega)).reject ⟨p,r⟩
    by_cases e:x=5*a+1
    · subst x;exact h.point s ⟨p,r⟩
    by_cases e:x=4*a+1
    · subst x;exact h.left s ⟨p,r⟩
    by_cases e:x=4*a+2
    · subst x;exact h.two p
    by_cases e:x=5*a
    · subst x;exact h.b0 s d ⟨p,r⟩
    by_cases v:4*a+(m-1)≤x
    · exact h.high s d v (by omega) ⟨p,r⟩
    by_cases e:x=4*a+(m-2)
    · subst x;exact h.miss p
    obtain ⟨y,l,b,q,ne⟩:=popOther (by omega) (by omega) p h.e
    let T:=duo a c P x y
    have eq:=dropTwo (a:=a) (c:=c) p q (Ne.symm ne) (by omega) (by omega) l b (by omega) (by omega)
    change pop T _ _ +2 = _ at eq
    have H:East a c m T := by
      refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
        fun _ lb ub=>⟨⟨h.f.haveAt _ lb ub,by unfold D;omega⟩,by unfold D;omega⟩⟩,
        ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.two p.1.1,
        fun z l u v=>⟨⟨h.full _ l u v,by unfold D;omega⟩,by unfold D;omega⟩,
        fun p=>h.empty p.1.1,fun p=>h.miss p.1.1,
        ⟨⟨h.last,by unfold D;omega⟩,by unfold D;omega⟩,fun z p=>h.top z p.1.1,?_⟩
      have :=h.e;omega
    exact (Interval.recursion.mp r).2 ⟨_,⟨q,by unfold D;omega⟩,
      ih _ (by omega : pop T (4*a+3) (4*a+(m-2))<n) H rfl⟩
end Window

theorem earlyDone (s:Bounds a c k m) (d:Window.Corner a c k m) : Early a c m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  intro P t l u f q
  refine Window.East.loss s d ⟨f,(q _ (by omega)).mpr (by omega),
    fun p=>by have :=(q _ (by omega)).mp p;omega,
    fun z l u v=>(q _ (by omega)).mpr (by omega),
    fun p=>by have :=(q _ (by omega)).mp p;omega,
    fun p=>by have :=(q _ (by omega)).mp p;omega,(q _ (by omega)).mpr (by omega),?_,?_⟩
  · intro z p
    by_cases v:z≤4*a
    · omega
    have :=(q _ (by omega)).mp p;omega
  have :=puncture (P:=P) (by omega:4*a+3≤4*a+t) (by omega:4*a+t<4*a+(m-2))
    (by intro z l u;rw [q _ (by omega)];omega)
  omega
#print axioms earlyDone
end Ends
end
end Screen.DuoPass.FanFifth
