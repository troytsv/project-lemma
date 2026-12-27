import WetEndTest
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem back (s : Bounds a c k m) (f : Ready a c P) (q0 : P (3*a))
    (h : ZeroRead.Head a j P) (lo : j≤m-4)
    (stop : ∀ z,P z → z<4*a)
    (d : ∀ i,i<a → (P (2*a+i) ↔ i≠k+m))
    (v : pop (hole a P) (m+1) (k+1)≤1)
    (h2 : P (3*a+(k+(m-2)))) (hn : ¬P (3*a+(k+(m-1)))) (hm : ¬P (3*a+(k+m)))
    (par : (weight a k P m + pop (hole a P) (m+1) (k+1))%2=0) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.e;have :=s.l;have :=s.w;have :=s.odd
  obtain ⟨r,g⟩ : ∃ r,m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,b⟩ : ∃ n,3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  have z : (CrestRead.outside m (Profile.slot a P) r 3,pop (hole a P) (m+1) (k+1)) ∈ CrestPass.rim := by
    rw [←g] at v
    rw [←g,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro i y w
    unfold Profile.slot
    rw [onB.mpr ((d _ (by omega)).mpr (by omega))]
    cases ink P (3*a+i) <;> decide
  refine (lowerBoard s.toSize (CrestWord.certify g b) f (fun _ u=>Nat.le_of_lt (stop _ u))).mp ?_
  have d0 : P (2*a) := by rw [show 2*a=2*a+0 by omega,d 0 (by omega)];omega
  rw [calculate,Profile.tip,onB.mpr d0,onB.mpr q0,
    offB.mpr (show ¬P (4*a) by intro p;have :=stop _ p;omega)]
  change CrestRead.inside (joint a k P) Profile.right n
    (header n (joint a k P) (CrestRead.outside m (Profile.slot a P) r 3))=1
  have reg (i) (l : 1≤i) (u : i<m) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    unfold joint
    rw [Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
      onB.mpr ((d i (by omega)).mpr (by omega)),onB.mpr ((d (k+i) (by omega)).mpr (by omega))]
  have end₀ : joint a k P (3+2*n+3)=⟨ink P (3*a+m),true,false,false⟩ := by
    rw [b,joint,Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
      onB.mpr ((d m (by omega)).mpr (by omega)),offB.mpr hm,
      offB.mpr (mt (d (k+m) (by omega)).mp (by omega))]
  have end₁ :=reg (3+2*n+2) (by omega) (by omega)
  have end₂ :=reg (3+2*n+1) (by omega) (by omega)
  rw [offB.mpr (show ¬P (3*a+(k+(3+2*n+2))) by rwa [show 3+2*n+2=m-1 by omega])] at end₁
  rw [onB.mpr (show P (3*a+(k+(3+2*n+1))) by rwa [show 3+2*n+1=m-2 by omega])] at end₂
  refine Tilt.flow n (b:=ink P (3*a+(3+2*n+1))) h (h.holes _ (by omega) h.pos) ?_ ?_ (by omega)
  · intro i l t;rw [reg i l (by omega)]
    cases ink P (3*a+i) <;> cases ink P (3*a+(k+i)) <;> decide
  rw [header,end₀,end₁,end₂]
  refine headerCell _ _ _ z v ?_
  rw [show weight a k P m=weight a k P (3+2*n+3) by rw [b],
      growW,growW,growW,end₀,end₁,end₂] at par
  simp only [gap,show space true=0 from rfl,show space false=1 from rfl] at par
  omega

#print axioms back
end
end Screen.Coast.Wet
