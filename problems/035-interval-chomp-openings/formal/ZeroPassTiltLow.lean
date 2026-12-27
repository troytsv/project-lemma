import ZeroPassTiltTrace
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem reject (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (a0 : P (4*a))
    (cap : ∀ y, P y → 4*a<y → 4*a+k<y) (l : 2≤t) (u : t<n) :
    ¬goodAt a c off P (2*a+t) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨r,e⟩ : ∃ r,n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,v⟩ : ∃ m,3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  let R := cut a c P (2*a+t)
  rintro ⟨_,h⟩
  have cR (y) (p : R y) : y≤4*a := by
    apply Nat.le_of_not_gt;intro d
    have :=cap y p.1 d;exact p.2 (by unfold D;omega)
  have g:=calculate.mp ((lowerBoard sz.toSize (CrestWord.certify e v)
    (f.toReady.keep sz.toSize (by omega)) cR).mpr h)
  have gd (i) (w : i<a) : R (2*a+i) ↔ i≠t := by
    unfold R cut D
    simp only [f.haveAt (2*a+i) (by omega) (by omega),true_and];omega
  have gq (i) (w : i≤a) : R (3*a+i) ↔ P (3*a+i) ∧ (i<t ∨ k+t<i) := by
    unfold R cut;apply and_congr_right;intro _;unfold D;omega
  have tp : Profile.tip a R=⟨true,true,true⟩ := by
    simp only [Profile.tip,Tip.mk.injEq,onB]
    exact ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
      ⟨q0,by unfold D;omega⟩,⟨a0,by unfold D;omega⟩⟩
  have slots (j) (lb:n<j) (ub:j≤n+(1+2*r)) : Profile.slot a R j=lit := by
    rw [slotLit,gd _ (by omega),gq _ (by omega)];exact ⟨fun b=>by have :=b.2;omega,by omega⟩
  change CrestRead.inside (joint a k R) (Profile.tip a R) m (header m (joint a k R)
    (outside n (Profile.slot a R) r 3))=1 at g
  rw [tp,normal r slots] at g
  refine Slant.join m _ (fun i=> if i<t then 1 else 0) ?_ (by split <;> omega)
      (by split <;> omega) ?_ g
  · simp only [joint,Profile.pair,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,gd _ (by omega),gd _ (by omega),gq _ (by omega)]
    exact ⟨fun p=>q1 p.1,by omega,fun p=>p.2 (by unfold D;omega),by omega⟩
  intro z b
  unfold joint
  rw [Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,onB.mpr ((gd (k+(z+1)) (by omega)).mpr (by omega))]
  by_cases i : z+1<t
  · rw [ite_eq_left i,ite_eq_left (show z<t by omega),
      offB.mpr (fun p : R (3*a+(k+(z+1)))=>p.2 (by unfold D;omega)),
      onB.mpr ((gd (z+1) (by omega)).mpr (by omega))]
    cases ink R (3*a+(z+1)) <;> decide
  rw [ite_eq_right i,offB.mpr (fun p : R (3*a+(z+1))=>p.2 (by unfold D;omega))]
  by_cases d : z<t
  · rw [ite_eq_left d,offB.mpr (fun p : R (3*a+(k+(z+1)))=>p.2 (by unfold D;omega)),
      offB.mpr (mt (gd (z+1) (by omega)).mp (by omega))];decide
  rw [ite_eq_right d,onB.mpr ((gd (z+1) (by omega)).mpr (by omega))]
  cases ink R (3*a+(k+(z+1))) <;> decide

#print axioms reject

end
end Screen.DuoPass.FifthHigh.Slant
