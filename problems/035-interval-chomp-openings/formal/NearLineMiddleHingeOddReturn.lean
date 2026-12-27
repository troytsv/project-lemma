import NearLineMiddleHingeOddSpec
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem pack (s : Size a c) (f : Frame a c P) (roof : ∀ z,P z → z<3*a)
    (eb : above a P%2=1) (last : ¬P (2*a-1)) (zero : P a) (o : P (2*a))
    (b1 : b%2=1) (hold : P (a+b)) (bp : pairs P (a+1) (a+b))
    (lt : b<w) (wt : w≤c-2) (low : U a P w%2=0) (high : H a c P w%2=1)
    (odd : l%2=1) (le : l≤b) (sh : pairs P (2*a+1) (2*a+l))
    (stop : ∀ i,Left a c P i → i<l) (even : F a c P%2=0)
    (strict : ∀ i,0<i → Left a c P i → ∀ j,Right a c P j → i<j) :
    Pen.Ret a c b w P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine ⟨f,roof,b1,lt,wt,eb,last,zero,o,hold,bp,low,high,?_,even,strict⟩
  intro i d v e
  have q : T a P l%2=1 := by
    change pop P (2*a) (2*a+l)%2=1
    rw [firstBit o (by omega)]
    have :=sh.even (by omega);omega
  have g : i<l := by
    by_cases z : i<l
    · exact z
    unfold T at e q
    rw [Gap.add _ (j:=2*a+l) (by omega) (by omega),pop0 (l:=2*a+l) (by
      intro y b h p
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤y by omega)
      have :=stop v ⟨by omega,p⟩;omega)] at e
    omega
  obtain ⟨_,r,n⟩ := splitShift (x:=2*a+i) sh o odd (by omega) (by omega) e
  have m := sh (2*a+i-1) (by omega) (by omega) (by omega)
  rw [show 2*a+i-1+1=2*a+i by omega] at m
  exact ⟨by omega,by omega,by rwa [show 2*a+(i-1)=2*a+i-1 by omega],m.mp n,by omega,
    .inl ⟨by omega,by omega⟩⟩

theorem Rack.ends (s : Size a c) (h : Rack a c t u P)
    (l : 2*a+k a c≤x) (q : P x) :
    Pen.Ret a c (t-1) (t+1) (duo a c P (2*a+(t-1)) x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have r:=h.roof _ q
  let Q:=duo a c P (2*a+(t-1)) x
  have same (z) (l : z<3*a) (m : z≠2*a+(t-1)) (n : z≠x) : Q z ↔ P z :=
    duoSame (by omega) (by omega) m n
  have eq (l r) (b : r≤2*a) : pop Q l r=pop P l r :=
    popEq (fun _ _ _ => same _ (by omega) (by omega) (by omega))
  have v := h.lowCount s (i:=t+1) (by omega) (by omega)
  have w := h.highCount s (i:=t+1) (by omega)
  have n : F a c Q+1=F a c P := by
    apply popDrop l r q
    intro z d e;unfold Q
    rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro;omega
  apply pack (P:=Q) (l:=t-1) s (duoFrame h.toFrame (by omega) (by omega))
    (fun _ p => h.roof _ p.1.1) _ (fun p =>h.last s p.1.1)
    ((same _ (by omega) (by omega) (by omega)).mpr h.zero)
    ((same _ (by omega) (by omega) (by omega)).mpr h.origin)
    (by omega) _ _ (by omega) (by omega) _ _ (by omega) (by omega)
    (h.shift.byEq (by omega) (fun _ _ _ =>same _ (by omega) (by omega) (by omega)))
    _ (by have :=h.farOdd;omega) (fun i d p j g => h.strict _ d ⟨p.1,p.2.1.1⟩ _ ⟨g.1,g.2.1.1⟩)
  · unfold above;rw [eq _ _ (by omega)];exact h.eb
  · exact (same _ (by omega) (by omega) (by omega)).mpr ((h.front _ (by omega)).mpr (by omega))
  · intro z b d _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [same _ (by omega) (by omega) (by omega),same _ (by omega) (by omega) (by omega),
      Nat.add_assoc,h.front _ (by omega),h.front _ (by omega)];omega
  · unfold U at *;rw [eq _ _ (by omega)];omega
  · unfold H at *;rw [eq _ _ (by omega)];omega
  intro i p
  have :=h.small i ⟨p.1,p.2.1.1⟩
  have :=p.2.1.2;unfold D at this;omega

#print axioms Rack.ends

end
end NearPass.Hinge.OddFar
