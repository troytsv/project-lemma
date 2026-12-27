import NearLineMiddleSwitchMid
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem OddHigh.cross (s : Size a c) (u : OddHigh a c q v P)
    (p : P x) (b : 3*a≤x) (r : x<3*a+(c-2)) (w : P y) (d : 3*a+(c-2)≤y) :
    Band.pair a c P x y := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.zone s y w
  have :=u.start;have :=u.endAt;have :=u.counts s
  let Q:=duo a c P x y
  have m : ∀ z,z<3*a → (Q z ↔ P z):=fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have n : T a Q a=T a P a:=popEq (fun _ _ _=>m _ (by omega))
  have j : pop Q (3*a) (3*a+(c-2))+1=pop P (3*a) (3*a+(c-2)):=popDrop b r p
    (by intro z l v;unfold Q;rw [duoBefore (by omega) (by omega)];simp [show z≠y by omega])
  have t : pop Q (3*a+(c-2)) (3*a+(c-1+q))+1=pop P (3*a+(c-2)) (3*a+(c-1+q)):=
    popDrop d (by omega) w (by intro z l v;unfold Q;rw [duoBefore (by omega) (by omega)];simp [show z≠x by omega])
  refine both p w (by omega) (by omega) (by omega) ((common s).mid (j:=c-1+q) (P:=Q)
    (duoFrame u.toFrame (by omega) (by omega)) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) (by omega))
  · intro i l;rw [m _ (by omega),u.row _ (by omega) (by omega)];omega
  · intro i l;exact (m _ (by omega)).mpr ((u.line _ (by omega) (by omega)).mpr (by omega))
  intro z p;have := u.zone s _ p.1.1;omega

theorem OddHigh.upper (s : Size a c) (u : OddHigh a c q v P)
    (p : P x) (b : 2*a≤x) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  by_cases g : x<3*a
  · exact Mid.meetC s (common s).hall u.toFrame ((u.row _ (by omega) (by omega)).mpr (by omega))
      (fun z p=>by have := u.zone s _ p;omega) (u.counts s).1 (u.counts s).2
      ((u.line _ (by omega) (by omega)).mpr (by omega)) b g p
  intro h;apply (recursion.mp h).2
  by_cases d : x<3*a+(c-2)
  · obtain ⟨y,l,r,t⟩:=popPoint (show pop P (3*a+(c-2)) (3*a+(c-1+q))≠0 by have := u.endAt;omega)
    exact ⟨_,(u.cross s p (by omega) d t l).1⟩
  obtain ⟨y,l,r,t⟩:=popPoint (show pop P (3*a) (3*a+(c-2))≠0 by have := u.start;omega)
  exact ⟨_,(u.cross s t l r p (by omega)).2⟩

#print axioms OddHigh.upper
end
end NearPass.Switch
