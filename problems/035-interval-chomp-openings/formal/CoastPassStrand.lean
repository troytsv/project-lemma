import CoastPassPOdd
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

def chip (b : Bool) : Joint := ⟨b,true,true,true⟩
def runs (z p : Bool) : List Nat :=
  if z then if p then [177,178,731] else [176,179,691]
  else if p then [216,199] else [197]

theorem read {z : Bool} (b : Nat → Bool) (r : Nat) (t : Nat)
    (f : Nat → Joint) (end1 : f 1=behindH) (end2 : f 2=behindH)
    (shape : ∀ i,3≤i → i≤3+2*r → f i=chip (b i))
    (eq : ∀ i,3≤i → i≤3+2*r → i%2=1 → b i=b (i+1))
    (run : t ∈ runs z (b (3+2*r))) :
    inside f ⟨true,true,z⟩ r t = 1 := by
  induction r generalizing t with
  | zero =>
    rw [inside,shape _ (by omega) (by omega),end1,end2]
    change t ∈ runs z (b 3) at run
    have d : (runs z (b 3)).all (fun w=>doneAt (chip (b 3)) behindH behindH ⟨true,true,z⟩ w==1) = true := by
      cases z <;> cases b 3 <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp d _ run)
  | succ r ih =>
    rw [inside,shape _ (by omega) (by omega),shape _ (by omega) (by omega),
      ←eq (3+2*r) (by omega) (by omega) (by omega)]
    refine ih _ (fun i l u=>shape _ l (by omega)) (fun i l u=>eq _ l (by omega)) ?_
    have d : (runs z (b (3+2*r+2))).all (fun w=> decide
       (stride (chip (b (3+2*r+2))) (chip (b (3+2*r))) w ∈ runs z (b (3+2*r)))) = true := by
      cases z <;> cases b (3+2*r+2) <;> cases b (3+2*r) <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp d _ run)

def twinned (n l : Nat) (P : Board) :=
  ∀ i,1≤i → i<n → i%2=1 → (P (l+i) ↔ P (l+(i+1)))

structure Core (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  mid : ∀ i, n<i → i<k+n → (P (3*a+i) ↔ i≠n+1)
  tip : P (4*a) ↔ ¬P (3*a+(k+n))
  pair : twinned n (3*a) P

theorem Core.center (s : Bounds a c k n) (d : Core a c k n P) :
    pop (CrestPass.hole a P) (n+1) (k+1) = 1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  apply popSingle (x:=n+1) (by omega) (by omega)
  · unfold CrestPass.hole;rw [d.mid _ (by omega) (by omega)];omega
  intro z l u h;unfold CrestPass.hole at h;rw [d.mid _ (by omega) (by omega)] at h;omega

theorem Core.stop (s : Bounds a c k n) (d : Core a c k n P)
    (cap:∀ z,P z → z≤4*a) (q:¬P (3*a+1)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have cm :=d.center s
  refine readBoard s.toSize s.e (by omega) d.f d.q0 cap (by omega) ?_
  intro r b eq h _
  rw [cm] at h
  simp [rim] at h
  have w (i) (l:1≤i) (u:i≤n) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    rw [joint,onB.mpr (d.f.haveAt (2*a+i) (by omega) (by omega)),onB.mpr (d.f.haveAt (2*a+k+i) (by omega) (by omega)),
      Nat.add_assoc]
  have ct (i) (l:1≤i) (u:i<n) : joint a k P i = chip (ink P (3*a+i)) := by
    rw [w _ l (by omega),onB.mpr ((d.mid (k+i) (by omega) (by omega)).mpr (by omega))];rfl
  have e (i) (l:1≤i) (u:i<n) (o:i%2=1) : ink P (3*a+i) = ink P (3*a+(i+1)) := by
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
    z,e (3+2*r) (by omega) (by omega) (by omega),e (3+2*r+2) (by omega) (by omega) (by omega),show 3+2*r+2+1=n by omega]
  rcases h with rfl|rfl <;> cases ink P (4*a) <;> cases ink P (3*a+n) <;>
    cases ink P (3*a+(3+2*r+1)) <;> decide +kernel

#print axioms Core.stop
end Strand
end
end Screen.Coast
