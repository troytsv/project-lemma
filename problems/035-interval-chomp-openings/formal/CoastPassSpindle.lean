import CoastPassStrand
import CoastPassTideOdd
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

def mark (p : Bool) : List Nat := if p then [198,199] else [197,773]

theorem finish (b : Nat → Bool) (r : Nat) (t : Nat)
    (f : Nat → Joint) (end1 : f 1=behindH) (end2 : f 2=behindH)
    (shape : ∀ i,3≤i → i≤3+2*r → f i=chip (b i))
    (eq : ∀ i,3≤i → i<3+2*r → i%2=1 → b i=b (i+1))
    (run : t ∈ mark (b (3+2*r))) :
    inside f ⟨true,true,false⟩ r t = 1 := by
  induction r generalizing t with
  | zero =>
    rw [inside,shape _ (by omega) (by omega),end1,end2]
    change t ∈ mark (b 3) at run
    have d : (mark (b 3)).all (fun w=>doneAt (chip (b 3)) behindH behindH ⟨true,true,false⟩ w==1) = true := by
      cases b 3 <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp d _ run)
  | succ r ih =>
    rw [inside,shape _ (by omega) (by omega),shape _ (by omega) (by omega),
      ←eq (3+2*r) (by omega) (by omega) (by omega)]
    refine ih _ (fun i l u=>shape _ l (by omega)) (fun i l u=>eq _ l (by omega)) ?_
    have d : (mark (b (3+2*r+2))).all (fun w=> decide
       (stride (chip (b (3+2*r+2))) (chip (b (3+2*r))) w ∈ mark (b (3+2*r)))) = true := by
      cases b (3+2*r+2) <;> cases b (3+2*r) <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp d _ run)


structure End (a c k n : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  q0:P (3*a)
  no2:¬P (3*a+2)
  hi:∀ i,n≤i → i<a → P (3*a+i)
  pair:∀ i,3≤i → i<n-3 → i%2=1 → (P (3*a+i) ↔ P (3*a+(i+1)))
  last:P (3*a+(n-3)) ↔ P (3*a+(n-1))
  pen:¬P (3*a+(n-2))
  a0:¬P (4*a)

theorem bareEnd (s : Bounds a c k n) (d : End a c k n P)
    (cap:∀ z,P z → z≤4*a) (q:¬P (3*a+1)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have cm : pop (CrestPass.hole a P) (n+1) (k+1)=0 := by
    exact pop0 (by intro i l u h;exact h (d.hi _ (by omega) (by omega)))
  refine readBoard s.toSize s.e (by omega) d.f d.q0 cap (by omega) ?_
  intro r b eq h _
  rw [cm] at h
  simp [rim] at h
  have w (i) (l:1≤i) (u:i≤n) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    rw [joint,onB.mpr (d.f.haveAt (2*a+i) (by omega) (by omega)),onB.mpr (d.f.haveAt (2*a+k+i) (by omega) (by omega)),
      Nat.add_assoc]
  have ct (i) (l:1≤i) (u:i≤n) : joint a k P i = chip (ink P (3*a+i)) := by
    rw [w _ l (by omega),onB.mpr (d.hi (k+i) (by omega) (by omega))];rfl
  have e (i) (l:1≤i) (u:i<n-3) (o:i%2=1) : ink P (3*a+i) = ink P (3*a+(i+1)) := by
    unfold ink
    by_cases v:i=1
    · subst i;rw [propext (iff_of_false q d.no2)]
    rw [propext (d.pair _ (by omega) (by omega) o)]
  rw [offB.mpr d.a0]
  apply finish (fun i=>ink P (3*a+i)) r
  · rw [ct 1 (by omega) (by omega),offB.mpr q];rfl
  · rw [ct 2 (by omega) (by omega),←e 1 (by omega) (by omega) (by omega),offB.mpr q];rfl
  · exact fun i l u=>ct i (by omega) (by omega)
  · exact fun i l u=>e i (by omega) (by omega)

  have z : ink P (3*a+(n-3))=ink P (3*a+(n-1)):=by unfold ink;rw [propext d.last]
  rw [header,eq,ct _ (by omega) (by omega),ct _ (by omega) (by omega),ct _ (by omega) (by omega),
    show 3+2*r+2=n-1 by omega,show 3+2*r+1=n-2 by omega,show 3+2*r=n-3 by omega,
    onB.mpr (d.hi n (by omega) (by omega)),offB.mpr d.pen,z,h]
  cases ink P (3*a+(n-1)) <;> decide +kernel
#print axioms bareEnd
end Strand
end
end Screen.Coast
