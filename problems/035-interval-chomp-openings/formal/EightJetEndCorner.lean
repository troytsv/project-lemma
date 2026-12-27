import EightJetEndBranch
import EightJetEndBelt
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}

theorem Base.before (b:Base a P f) (tab:Complete) (x:Nat) (h:x<3*a-14)
    (special:x=2*a-3→stop a P x) : stop a P x := by
  have lo:=b.lo
  by_cases p:P x
  case neg => exact fun v=>p v.1
  have r:=b.front.1 _ p
  unfold initial hole at r
  by_cases u:x<11
  · exact b.smallJ tab u
  by_cases t:x<a-12
  · have q:=b.jRow (j:=x+1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at q
  by_cases d:x≤a+4
  · let i:=x-(a-14)
    have l:11≤i ∧ i≤18:=by unfold i;omega
    have v:pos a i=x:=by unfold pos;rw [ite_eq_right (by omega),ite_eq_left (by omega)];unfold i;omega
    rw [←v]
    by_cases w:i<14
    · exact warmStop b (by omega)
    exact b.inner tab (by omega) (by omega)
  by_cases e:x<a+11
  · have q:=b.kSmall (i:=x-(a-1)) (by omega) (by omega)
    rwa [show a-1+(x-(a-1))=x by omega] at q
  by_cases y:x≤2*a-4
  · exact (b.belt tab (by omega) y p).2
  by_cases g:x=2*a-3
  · exact special g
  by_cases z:x<2*a+5
  · let j:=x-(2*a-34)
    have l:32≤j ∧ j≤38:=by unfold j;omega
    have v:pos a j=x:=by unfold pos j;repeat' first|omega|split
    rw [←v]
    exact (b.low tab (by simp [arc];omega:arc 5 j)).2
  have q:=b.lTop (i:=x-(2*a-1)) (by omega) (by omega)
  rw [show 2*a-1+(x-(2*a-1))=x by omega] at q
  exact q p

theorem Base.exception (b:Base a P false) :
    Base a (duo a 8 P (2*a-3) (2*a-15)) true := by
  have lo:=b.lo
  refine ⟨lo,b.odd,(b.front.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),?_,?_⟩
  · intro z h;rw [duo,cut,cut,b.body _ h];unfold D initial hole;simp;omega
  rintro _ z ⟨⟨_,t⟩,v⟩;unfold D at t v;omega

theorem Base.last (b:Base a P true) (tab:Complete) : Loss a 8 (trigger a) P := by
  have lo:=b.lo
  refine recursion.mpr ⟨b.dark,?_⟩
  rintro ⟨x,p,h⟩
  have :=b.roof rfl _ p
  apply b.before tab x (by omega) _ ⟨p,h⟩
  intro e
  have q:=(b.body _ (by omega:x<3*a-14)).mp p
  simp [e] at q

theorem Base.clear (b:Base a P false) (tab:Complete) (x:Nat) (h:x<3*a-14) :
    stop a P x := by
  have lo:=b.lo
  apply b.before tab x h
  intro e;subst x
  have p:P (2*a-3):=by rw [b.body _ (by omega)];unfold initial hole;simp;omega
  have q:P (2*a-15):=by rw [b.body _ (by omega)];unfold initial hole;simp;omega
  exact (punch p q (by unfold D;omega) (by unfold D;omega) (b.exception.last tab)).1

end
end Interval.Eight.Jet.End
