import NearLineMiddleAnchorReserveCascade
import NearLineMiddleAnchorReserveBriefSpec
import NearLineMiddleFringeBriefLast
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

open NearPass.Index

theorem Brief.eb (s : Size a c) (u : Brief a c P) : above a P%2=0 :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have h : above a P+1=2*a-a:=Spine.missingCount (i:=a+(c-1)) (by omega) (by omega) u.row
  omega

theorem Brief.ec (s : Size a c) (u : Brief a c P) : T a P a%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have t : pop P (2*a) (2*a+(c-1))+1=2*a+(c-1)-2*a :=
    Spine.missingCount (i:=2*a+(c-3)) (by omega) (by omega)
      (by intro z h v;rw [u.left _ h (by omega)];omega)
  unfold T;rw [NearRim.popAdd _ (j:=2*a+(c-1)) (by omega) (by omega),
    pop0 (l:=2*a+(c-1)) (by intro z b d;rw [u.left _ (by omega) (by omega)];omega)]
  omega

theorem Brief.pairC (s : Size a c) (u : Brief a c P)
    (b:2*a≤x) (d:x<3*a) (p:P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine LowC.nearPair s (common s).hall u.toFrame ?_ (u.eb s) (u.ec s) b d p
    ((u.left _ (by omega) (by omega)).mpr (by omega))
  intro z h;by_cases v:2*a≤z ∧ z<3*a
  · have :=(u.left _ v.1 v.2).mp h;omega
  have :=u.bound _ h;omega

theorem Brief.free (s : Size a c) (u : Brief a c P) : AFree a c P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    ((u.row _ (by omega) (by omega)).mpr (by omega))
    (fun _=>(u.row _ (by omega) (by omega)).mpr (by omega))
  unfold U;rw [popfull (by intro z b d;rw [u.row _ b (by omega)];omega)];omega

theorem Brief.shell (s : Size a c) (u : Brief a c P)
    (v : i<c-2) (o : i%2=0) : pair a c P (a+i) (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (2*a-1)
  have p:=(u.row (a+i) (by omega) (by omega)).mpr (by omega)
  have q:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  have row (z) (b:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+i ∧ z≠2*a-1 :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b r]
  have col (z) (b:2*a≤z) : Q z ↔ z<2*a+i := by
    unfold Q;rw [duoEq];unfold D
    by_cases t:z<3*a
    · rw [u.left _ b t];omega
    exact iff_of_false (by rintro ⟨g,h⟩;have :=u.bound _ g;omega) (by omega)
  have e:above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=u.eb s
  apply both p q (by omega) (by omega) (by omega)
  refine shellLaw s (Table.highRule s) (P:=Q) (y:=i)
    ⟨duoFrame u.toFrame (by omega) (by omega),by omega,o,fun h=>h.1.2 (.inl rfl),
    fun h=>h.2 (.inl rfl),?_,?_,?_,?_,?_,by omega⟩
  · intro z h;by_cases j:2*a≤z
    · exact (col _ j).mp h
    omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  intro z b d t;rw [col _ (by omega),col _ (by omega)];omega

theorem Brief.low (s : Size a c) (u : Brief a c P) (d : i<c-2)
    (p : P (a+i)) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases e:i%2=0
  · have g:=(u.shell s d e).1;exact done g.1 g.2
  have n:U a P (c-2)%2=0:=by unfold U;rw [popfull (by intro z b r;rw [u.row _ b (by omega)];omega)];omega
  have last:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  apply LowC.hitLow s (lowLaw s) u.toFrame n (by omega) (Guarded.lastH s last)
    last d p ((u.row _ (by omega) (by omega)).mpr (by omega))
    ((u.left _ (by omega) (by omega)).mpr (by omega))
  right;unfold T;rw [popfull (by intro z b r;rw [u.left _ b (by omega)];omega)];omega


theorem Brief.middle (s : Size a c) (u : Brief a c P)
    (d:c-1<i) (v:i<k a c) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply done (survives ((u.row (2*a-1) (by omega) (by omega)).mpr (by omega)) (by omega) (by omega))
  apply briefEnds s (duoFrame u.toFrame (by omega) (by omega)) d v
  · intro z b r;rw [duoBefore (by omega) (by omega),u.row _ b r]
  intro z b;rw [duoEq];unfold D
  by_cases h:z<3*a
  · rw [u.left _ b h];omega
  exact iff_of_false (by rintro ⟨p,y⟩;have :=u.bound _ p;omega) (by omega)

theorem Brief.pen (s : Size a c) (u : Brief a c P)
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

theorem Brief.high (s : Size a c) (u : Brief a c P)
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

end
end NearPass.Anchor.Reserve
