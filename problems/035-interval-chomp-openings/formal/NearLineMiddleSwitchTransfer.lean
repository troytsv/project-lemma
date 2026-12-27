import NearLineMiddleSwitchPacket
import NearLineMiddlePassIndexTable
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem spine (s : Size a c) : Anchor.Spine.Law a c :=
  Anchor.Spine.packetFamily s (lowLaw s) (Table.highRule s) (common s).hall
    (Table.shortRule s) (Table.prot s) (Table.origin s)

theorem Case.special (s : Size a c) (u : Case a c q v x P) (w : v=q+3)
    (d : ∀ z,3*a≤z → z<3*a+v → (P z ↔ z=3*a+q)) :
    Band.pair a c P (a+(v-1)) (3*a+q) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  have e : duo a c P (a+(v-1)) (3*a+q)=duo a c (substitute a v P) (a+(v-1)) (3*a+(v-2)) := by
    funext z;apply propext;rw [duoEq,duoEq]
    by_cases g : z<3*a
    · unfold substitute D;by_cases h : P z <;> simp [h] <;> omega
    have n : P z → z=3*a+q:=fun p=>(d z (by omega) (u.tail z p (by omega)).2).mp p
    unfold substitute D;exact iff_of_false (by intro b;have := n b.1;omega) (by omega)
  have f := (spine s).first ((u.replace s w).change s rfl)
  rw [←e] at f
  have p:=(u.row (a+(v-1)) (by omega) (by omega)).mpr (by omega)
  have t:=(d (3*a+q) (by omega) (by omega)).mpr rfl
  have g : ¬D a c (a+(v-1)) (3*a+q):=by unfold D;omega
  exact ⟨⟨⟨t,g⟩,f⟩,survives p (by omega) (by omega),by rwa [Mid.swap] at f⟩

theorem Case.same (s : Size a c) (u : Case a c q v x P)
    (r : y<2*a) (d : y≤a+q ∨ a+2*(c-1)≤y) :
    cut a c P y=cut a c (substitute a v P) y := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  funext z;apply propext
  by_cases g : z<3*a
  · unfold cut substitute;rw [or_iff_left (by omega),and_iff_left g]
  have n : P z → 3*a+q≤z ∧ z<3*a+v:=fun p=>u.tail _ p (by omega)
  unfold cut substitute D;exact iff_of_false (by intro b;have := n b.1;omega) (by omega)

#print axioms Case.special
end
end NearPass.Switch
