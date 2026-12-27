import ZeroPassWipe
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem rim (sz : Bounds a c k m) (f : Ready a c P) (u : Head a j P)
    (q0 : P (3*a)) (cap : ∀ z, P z → z<4*a)
    (D : ∀ i, i<a → (P (2*a+i) ↔ i≠k+m))
    (V : ∀ i, m<i → i≤k → (P (3*a+i) ↔ i≠m+1))
    (lo : ∀ i, m-2≤i → i≤m → P (3*a+i))
    (hm : ¬P (3*a+(k+m))) (hn : ¬P (3*a+(k+(m-1))))
    (b : weight a k P m%2=1) : Loss a c off P := by
  have :=sz.w;have :=sz.l;have :=sz.offset;have :=sz.sum
  refine check sz .dent f (by rw [show 2*a=2*a+0 by omega,D _ (by omega)];omega) q0 cap
    (fun i l t=>⟨V i l t,(D i (by omega)).mpr (by omega)⟩) ?_
  intro r d
  have reg (i) (l : 1≤i) (u : i<m) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    unfold joint
    rw [Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
      onB.mpr ((D i (by omega)).mpr (by omega)),onB.mpr ((D (k+i) (by omega)).mpr (by omega))]
  have o : joint a k P (3+2*r+3)=⟨true,true,false,false⟩ := by
    rw [d,joint,Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,onB.mpr (lo _ (by omega) (by omega)),
      onB.mpr ((D m (by omega)).mpr (by omega)),offB.mpr hm,
      offB.mpr (mt (D (k+m) (by omega)).mp (by omega))]
  have v : joint a k P (3+2*r+2)=⟨true,true,false,true⟩ := by
    rw [reg _ (by omega) (by omega),onB.mpr (lo _ (by omega) (by omega)),
      show 3+2*r+2=m-1 by omega,offB.mpr hn]
  have w :=reg (3+2*r+1) (by omega) (by omega)
  rw [onB.mpr (lo _ (by omega) (by omega))] at w
  refine flow .rimQ r (j:=j) (b:=true) (fun _=>u) (u.holes _ (by omega) u.pos) ?_ ?_ (by intros;rfl)
  · intro i l t;rw [reg i l (by omega)]
    cases ink P (3*a+i) <;> cases ink P (3*a+(k+i)) <;> decide
  rw [←d,growW,growW,growW,o,v,w] at b
  rw [header,o,v,w]
  cases e:ink P (3*a+(k+(3+2*r+1)))
  · rw [e] at b
    simp [gap,space] at b
    rw [show weight a k P (3+2*r)%2=0 by omega]
    decide +kernel
  rw [e] at b
  simp [gap,space] at b
  rw [show weight a k P (3+2*r)%2=1 by omega]
  decide +kernel

end
end Screen.DuoPass.FifthHigh.ZeroRead
