import NearLineMiddleFringeBriefLast
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem BriefBoard.middle (s : Size a c) (u : BriefBoard a c P)
    (d:c-1<i) (v:i<k a c) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply done (survives ((u.row (2*a-1) (by omega) (by omega)).mpr (by omega)) (by omega) (by omega))
  apply briefEnds s (duoFrame u.toFrame (by omega) (by omega)) d v
  · intro z b r;rw [duoBefore (by omega) (by omega),u.row _ b r]
  intro z b;rw [duoEq];unfold D
  by_cases h:z<3*a
  · rw [u.left _ b h];omega
  exact iff_of_false (by rintro ⟨p,y⟩;have :=u.bound _ p;omega) (by omega)

theorem BriefBoard.pen (s : Size a c) (u : BriefBoard a c P)
    (i' : i=a-2) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=cut a c P (a+i)
  have row (z) (b:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+i := by
    unfold Q cut;rw [u.row _ b r];unfold D;omega
  have col (z) (b:2*a≤z) (r:z<2*a+(c-3)) : Q z :=by
    unfold Q cut;rw [u.left _ b (by omega)];unfold D;omega
  have ub : U a Q (c-3)=c-3 := by
    unfold U;rw [popfull (by intro z b r;rw [row _ b (by omega)];omega)];omega
  have tc : T a Q (c-3)=c-3 :=by unfold T;rw [popfull col];omega
  have last:=(row (2*a-1) (by omega) (by omega)).mpr (by omega)
  have hi:H a c Q (c-3)=1:=popSingle (by omega) (by omega) last
    (by intro z b r p;have :=(row _ (by omega) r).mp p;omega)
  have g:= (lowLaw s Q (u.toFrame.keep (by omega)) (c-3) (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨col _ (by omega) (by omega),by omega,hi,last⟩⟩
  exact done g.1 g.2

theorem BriefBoard.high (s : Size a c) (u : BriefBoard a c P)
    (d:k a c≤i) (v:i≤a-3) (p : P (a+i)) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (2*a+(c-2))
  have q:=(u.left (2*a+(c-2)) (by omega) (by omega)).mpr (by omega)
  have b (z) (l:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+i :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ l r];omega
  have h (z) (l:2*a≤z) : Q z ↔ z<2*a+(c-3) :=by
    unfold Q;rw [duoEq];unfold D
    by_cases m:z<3*a
    · rw [u.left _ l m];omega
    exact iff_of_false (by rintro ⟨p,y⟩;have :=u.bound _ p;omega) (by omega)
  have n : above a Q+1=above a P:=by
    have e:above a Q=above a (cut a c P (a+i)):=cPop (by omega) (by omega)
    rw [e];exact dPop (by omega) (by omega) (by omega) p
  have :=u.eb s
  apply done (survives q (by omega) (by omega))
  refine (Table.prot s).odd (P:=Q) (r:=c-3) (duoFrame u.toFrame (by omega) (by omega))
    ?_ (by omega) (by omega) (by omega) (fun _ _=>(h _ (by omega)).mpr (by omega))
    (by rw [h _ (by omega)];omega) ?_ (by omega) ?_
    ((b _ (by omega) (by omega)).mpr (by omega))
    ((b _ (by omega) (by omega)).mpr (by omega)) (by intros;omega)
  · intro z p;by_cases l:2*a≤z
    · have :=(h _ l).mp p;omega
    omega
  · unfold T
    rw [NearRim.popAdd _ (j:=2*a+(c-3)) (by omega) (by omega),
      popfull (r:=2*a+(c-3)) (fun _ b d=>(h _ b).mpr d),
      pop0 (l:=2*a+(c-3)) (by intro z b d;rw [h _ (by omega)];omega)]
    omega
  unfold U;rw [popfull (by intro z l d;rw [b _ l (by omega)];omega)];omega

#print axioms BriefBoard.high

end
end NearPass.Index
