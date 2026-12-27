import NearLineMiddleHingeOddReturn
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


def punch (a c t y : Nat) (P : Board) := duo a c P (a+y) (a+(t-1))

theorem Rack.fork (s : Size a c) (h : Rack a c t u P) (p : P (a+y)) (b : u+1<y) (r : y<a) :
    ∃ w, t+1<w ∧ w≤c-2 ∧ U a (punch a c t y P) w%2=0 ∧ H a c (punch a c t y P) w%2=1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  let Q:=punch a c t y P
  have e (i) (l : t≤i) (d : i≤u+1) : U a Q i+1=U a P i := by
    apply popDrop (x:=a+(t-1)) (by omega) (by omega) ((h.front _ (by omega)).mpr (by omega))
    intro z l r;unfold Q punch
    rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro;omega
  by_cases f : y<k a c+(u+1)
  · have x : H a c Q (u+1)=H a c P (u+1) :=
      popEq fun _ _ _ =>duoSame (by omega) (by omega) (by omega) (by omega)
    have z : U a P (u+1)=U a P u := by
      unfold U
      rw [←Nat.add_assoc,pop,ite_eq_left (by omega),
        bit0 (show ¬P (a+u) by rw [h.front _ (by omega)];omega),Nat.add_zero]
    have :=h.lowCount s (i:=u) (by omega) (by omega)
    have :=h.highCount s (i:=u+1) (by omega)
    have :=e (u+1) (by omega) (by omega)
    exact ⟨u+1,by omega,by omega,show U a Q (u+1)%2=0 by omega,
      show H a c Q (u+1)%2=1 by omega⟩
  have x : H a c Q (t+2)+1=H a c P (t+2) := by
    apply popDrop (by omega) (by omega) p
    intro z l r;unfold Q punch
    rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro;omega
  have :=h.lowCount s (i:=t+2) (by omega) (by omega)
  have :=h.highCount s (i:=t+2) (by omega)
  have :=e (t+2) (by omega) (by omega)
  exact ⟨t+2,by omega,by omega,show U a Q (t+2)%2=0 by omega,
      show H a c Q (t+2)%2=1 by omega⟩

theorem Rack.bothHigh (s : Size a c) (h : Rack a c t u P) (p : P (a+y)) (b : u+1<y) (r : y<a)
    (v : F a c (cut a c P (a+y))%2=0) :
    ∃ w, Pen.Ret a c (t+1) w (punch a c t y P) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  let Q:=punch a c t y P
  obtain ⟨w,l,d,z,g⟩:=h.fork s p b r
  have q : P (a+(t-1)) := (h.front _ (by omega)).mpr (by omega)
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eq (z) (l : z<2*a+t-1) : Q z ↔ P z ∧ z≠a+y ∧ z≠a+(t-1) :=
    duoBefore (by omega) (by omega)
  have back : F a c Q=F a c (cut a c P (a+y)) := by
    apply fEq s
    intro i
    unfold Right
    apply and_congr_right;intro r
    change cut a c (cut a c P (a+y)) (a+(t-1)) _ ↔ _
    refine ⟨And.left,fun d => ⟨d,?_⟩⟩
    have :=h.big _ ⟨r,d.1⟩;unfold D;omega
  refine ⟨w,pack (P:=Q) (l:=t-1) s (duoFrame h.toFrame (by omega) (by omega))
    (fun _ p => h.roof _ p.1.1) (by have :=h.eb;omega) (fun p =>h.last s p.1.1)
    ((eq _ (by omega)).mpr ⟨h.zero,by omega,by omega⟩)
    ((eq _ (by omega)).mpr ⟨h.origin,by omega,by omega⟩)
    (by omega) ((eq _ (by omega)).mpr ⟨(h.front _ (by omega)).mpr (by omega),by omega,by omega⟩)
    ?_ l d z g (by omega) (by omega) ?_ ?_ (by rw [back];exact v)
    (fun i d p j g => h.strict _ d ⟨p.1,p.2.1.1⟩ _ ⟨g.1,g.2.1.1⟩)⟩
  · intro i b d e
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤i by omega)
    rw [eq _ (by omega),eq _ (by omega),Nat.add_assoc a j 1,h.front _ (by omega),h.front _ (by omega)];omega
  · apply h.shift.byEq (by omega)
    intro i d e;rw [eq _ (by omega)];apply and_iff_left;omega
  intro i q
  have :=h.small i ⟨q.1,q.2.1.1⟩
  have :=q.2.2;unfold D at this;omega

#print axioms Rack.bothHigh

end
end NearPass.Hinge.OddFar
