import CrossMatch
import CoastPassStrandLoss
namespace Screen.Coast.Cross.Shelf
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Strand

structure Base (a c k n : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  q0:P (3*a)
  pair:twinned (n-2) (3*a) P
  tri:(P (3*a+(n-1)) ↔ P (3*a+n) ∧ P (3*a+(n+1))) ∧ (P (3*a+n) ∨ P (3*a+(n+1)))
  mid:∀ i,n+2≤i → i<k+n → (P (3*a+i) ↔ i≠n+2)
  tip:P (4*a) ↔ ¬P (3*a+(k+n))

theorem Base.stop (s : Bounds a c k n) (d : Base a c k n P)
    (cap:∀ z,P z → z≤4*a) (q:¬P (3*a+1)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have cm:pop (CrestPass.hole a P) (n+1) (k+1)=bit (CrestPass.hole a P) (n+1)+1:=by
    rw [Rim.popAdd _ (j:=n+2) (by omega) (by omega),grow _ (by omega),
      pop0 (r:=n+1) (by intros;omega),Nat.zero_add]
    congr 1
    refine popSingle (x:=n+2) (by omega) (by omega) ?_ ?_
    · unfold CrestPass.hole;rw [d.mid _ (by omega) (by omega)];omega
    intro z l u h;unfold CrestPass.hole at h;rw [d.mid _ (by omega) (by omega)] at h;omega
  have db:=digit (CrestPass.hole a P) (n+1)
  refine readBoard s.toSize s.e (by omega) d.f d.q0 cap (by omega) ?_
  intro r b eq h _
  have w (i) (l:1≤i) (u:i≤n) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    rw [joint,onB.mpr (d.f.haveAt (2*a+i) (by omega) (by omega)),onB.mpr (d.f.haveAt (2*a+k+i) (by omega) (by omega)),
      Nat.add_assoc]
  have ct (i) (l:1≤i) (u:i<n) : joint a k P i = chip (ink P (3*a+i)) := by
    rw [w _ l (by omega),onB.mpr ((d.mid (k+i) (by omega) (by omega)).mpr (by omega))];rfl
  have e (i) (l:1≤i) (u:i<n-2) (o:i%2=1) : ink P (3*a+i) = ink P (3*a+(i+1)) := by
    unfold ink;rw [propext (d.pair _ l u o)]
  apply read (fun i=>ink P (3*a+i)) r
  · rw [ct 1 (by omega) (by omega),offB.mpr q];rfl
  · rw [ct 2 (by omega) (by omega),←e 1 (by omega) (by omega) (by omega),offB.mpr q];rfl
  · exact fun i l u=>ct i (by omega) (by omega)
  · exact fun i l u=>e i (by omega) (by omega)
  have z : ink P (3*a+(k+n)) = !(ink P (4*a)) := by
    by_cases m:P (4*a)
    · rw [onB.mpr m,offB.mpr (d.tip.mp m)];rfl
    rw [offB.mpr m,onB.mpr (Classical.byContradiction (mt d.tip.mpr m))];rfl

  rw [header,eq,w _ (by omega) (by omega),ct _ (by omega) (by omega),ct _ (by omega) (by omega),
    z,e (3+2*r) (by omega) (by omega) (by omega),show 3+2*r+2=n-1 by omega]
  rw [cm] at h
  by_cases last:P (3*a+(n+1))
  · have a₀:ink P (3*a+(n-1))=ink P (3*a+n):=by
      unfold ink;rw [propext d.tri.1,and_iff_left last]
    rw [a₀]
    rw [bit0 (show ¬CrestPass.hole a P (n+1) from fun u=>u last)] at h
    simp [rim] at h
    rcases h with rfl|rfl <;> cases ink P (4*a) <;> cases ink P (3*a+n) <;>
      cases ink P (3*a+(3+2*r+1)) <;> decide +kernel
  rw [offB.mpr (fun t=>last (d.tri.1.mp t).2),onB.mpr (d.tri.2.resolve_right last)]
  rw [bit1 (show CrestPass.hole a P (n+1) from last)] at h
  simp [rim] at h
  rcases h with rfl|rfl <;> cases ink P (4*a) <;> cases ink P (3*a+(3+2*r+1)) <;> decide +kernel

#print axioms Base.stop

end
end Screen.Coast.Cross.Shelf
