import EightQuietVFront
import EightQuietVCenter
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem State.jump (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) (s:y<12) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ target g y v (Jet.digits P a 12) n := by
  have h:=b.limits
  have t:∀ i,i≤width v → u%2^i=Jet.digits P a 12%2^i:=by
    intro i j;rw [←trunc j b.ueq,←trunc (by omega:i≤12) (P:=P) (a:=a) rfl]
  unfold target
  split
  · rename_i d
    rw [b.firstAt o hg d,first,first,t y (by omega),show 64=2^6 by decide,t 6 (by omega)]
  split
  · rename_i d;rw [b.secondAt o hg (by omega) d,second,second,t y (by omega)]
  have l:width v≤y:=by omega
  have lo:=b.lo
  have z:Rear.tally (Jet.digits P a 12) 6 (y-6)=pop P (a+6) (a+y):=by
    rw [show a+y=a+6+(y-6) by omega]
    apply Rear.tracks
    intro i r;rw [Jet.digBit _ _ (by omega),Nat.add_assoc]
  rw [b.centerAt o hg l (by omega),z,center,center,show 64=2^6 by decide,t 6 (by omega)]

theorem attack (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (front:Front a 8 allPts 0 P) (full:∀x,x<a→P x) (cap:∀z,P z→z<2*a+5) (h:y<12) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ target g y (Jet.digits P (2*a) 5)
      (Jet.digits P a 12) (Jet.digits P (2*a-7) 7) := by
  have b:State a (Jet.digits P (2*a) 5) (Jet.digits P a (width (Jet.digits P (2*a) 5)))
    (pop P (a+width (Jet.digits P (2*a) 5)) (2*a-7)) (Jet.digits P (2*a-7) 7) P:=
      ⟨lo,front,full,cap,rfl,rfl,rfl,rfl⟩
  exact b.jump o hg h
#print axioms attack

end
end Interval.Eight.Little
