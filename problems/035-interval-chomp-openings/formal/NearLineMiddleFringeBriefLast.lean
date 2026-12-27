import NearLineMiddleFringeBriefBase
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem briefEnds (s : Size a c) (f : Frame a c P) (lo : c-1<i) (hi : i<k a c)
    (row : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+(c-1) ∧ z≠a+i ∧ z≠2*a-1))
    (col : ∀ z, 2*a≤z → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+(c-3))) : Loss a c off P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have last : ¬P (2*a-1):=by rw [row _ (by omega) (by omega)];omega
  have n : pop P a (a+i)+1=a+i-a:=Spine.missingCount (i:=a+(c-1)) (by omega)
    (by omega) (by intro z b r;rw [row _ b (by omega)];omega)
  have m : pop P (a+i) (2*a-1)+1=2*a-1-(a+i):=Spine.missingCount (i:=a+i) (by omega)
    (by omega) (by intro z b r;rw [row _ (by omega) (by omega)];omega)
  refine Hinge.Last.good s (lowLaw s) (Table.highRule s) (t:=c-1)
    ⟨⟨f,by omega,by omega,by omega,by omega,by omega,by omega,?_,
      fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),col⟩,last,?_⟩
  · unfold above
    rw [NearRim.popAdd P (j:=a+i) (by omega) (by omega),
      NearRim.popAdd P (l:=a+i) (j:=2*a-1) (by omega) (by omega),
      pop0 (l:=2*a-1) (by intro z b r;rw [row _ (by omega) (by omega)];omega)]
    omega
  intro z b d e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega

theorem briefLast (s : Size a c) {q : Nat} {P : Board} (f : Frame a c P)
    (lo : 1≤q) (hi : q<c-2) (_odd : q%2=1)
    (row : ∀ i,i<a → (P (a+i) ↔ i≠c-1 ∧ i≠c-1+q ∧ i≠a-1))
    (col : ∀ z,2*a≤z → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+(c-3))) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply briefEnds (i:=c-1+q) s f (by omega) (by omega) _ col
  intro z b d
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
  rw [row _ (by omega)];omega

#print axioms briefLast

end
end NearPass.Index
