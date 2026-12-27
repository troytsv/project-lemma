import FanFifthPortTop
import FanFifthPortN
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

open FifthHigh
theorem Port.loss (s : Bounds a c k m) (g : Port a c k m i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨l,u,_,_⟩:=g.cap x p b
      obtain ⟨y,j',z,q,d⟩:=popOther (by omega : 4*a+k+1≤x) (by omega) p g.ev
      obtain ⟨e,_,w⟩:=Narrow.upperPair b (by omega) (by omega) z p q d.symm c
      let R:=Interval.duo a c P x y
      have dec := size_down (Q:=R) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) ?_ rfl⟩
      refine ⟨kept s.toSize g.f (by omega) (by omega),g.par,
        fun z l=>(e _ (by omega)).trans (g.q _ l),fun z p h=>g.cap _ p.1.1 h,?_⟩
      have w₀:=w (4*a+k+1) (5*a) (by omega) (by omega) j' z (by omega)
      have e:=g.ev;unfold ys at e ⊢;unfold Interval.duo at w₀;omega
    by_cases surv : ∃ z,4*a<z ∧ cut a c P x z
    case neg =>
      have t : CutFlow a c k m 0 i j (GapPass.short a P) := by
        refine ⟨GapPass.shorten g.f,fun z h=>h.2,g.par,.inl rfl,by omega,?_⟩
        intro z u;unfold GapPass.short;rw [g.q _ u];omega
      have e : cut a c (GapPass.short a P) x=cut a c P x := by
        funext z;apply propext
        exact ⟨fun p=>⟨p.1.1,p.2⟩,fun q=>⟨⟨q.1,Nat.le_of_not_gt fun h=>surv ⟨z,h,q⟩⟩,q.2⟩⟩
      exact (recursion.mp (t.loss s)).2 ⟨x,⟨p,by omega⟩,by rwa [e]⟩
    obtain ⟨z,w,q⟩:=surv
    by_cases u:x<3*a
    · exact g.north s p u q w ⟨p,r⟩
    by_cases e:x=3*a
    · subst x
      have f : Room a c (3*a+1) P := by
        refine ⟨g.f.toReady,?_⟩
        intro y l u;by_cases v:y<3*a
        · exact g.f.haveAt _ l v
        rw [show y=3*a by omega];exact p
      exact (CoastPass.zero s.toSize s.e f (by omega)).reject ⟨p,r⟩
    by_cases a:x=4*a
    · subst x;exact (g.top s).reject ⟨p,r⟩
    exact g.high s p (by omega) (by omega) q w ⟨p,r⟩
#print axioms Port.loss

end
end Screen.DuoPass.FanFifth
