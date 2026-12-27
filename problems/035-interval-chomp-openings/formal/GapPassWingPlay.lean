import GapPassWing
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass

variable (s : Bounds a c k n) (p : Wing a c k n i P)
include s p

theorem Wing.fall (b:P (5*a)) (l : 4*a+k+i<x) (u : x<5*a) (h:P x) :
    Answer a c P x (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨h,⟨b,by unfold D;omega⟩,Wing.trim (i:=i) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,?_,fun _ t=>p.top _ t.1.1,?_⟩
    (fun v=>v.2 (.inl rfl))⟩
  · intro z l;unfold duo cut D;rw [p.q _ l];omega
  have t:=popDrop (Q:=cut a c P x) (show 4*a+k+i+1≤x by omega) (show x<5*a+1 by omega) h
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have v:=popDrop (Q:=duo a c P x (5*a)) (show 4*a+k+i+1≤5*a by omega) (show 5*a<5*a+1 by omega)
    (show cut a c P x (5*a) from ⟨b,by unfold D;omega⟩)
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have :=p.par;omega

theorem Wing.play (sealB : P (5*a) → pop P (4*a+k+1) (5*a)%2=1 →
    ¬goodAt a c off P (3*a-1)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  by_cases b:P (5*a)
  case neg =>exact Wing.trim s p b
  have v:=p.par
  rw [grow _ (by omega),bit1 b] at v
  have o:pop P (4*a+k+1) (5*a)%2=1:=by
    rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
      pop0 (r:=4*a+k+i+1) (by intro z l u t;have :=p.top _ t;omega)];omega
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,l,d⟩
  by_cases w:4*a<x
  · have r:=(p.top _ l).resolve_left (by omega)
    by_cases e:x=5*a
    · subst x
      obtain ⟨y,l,u,t⟩:=popPoint (show pop P (4*a+k+i+1) (5*a)≠0 by omega)
      exact ((Wing.fall s p b l u t).flip (by unfold D;omega)).reject ⟨b,d⟩
    exact (Wing.fall s p b r.1 (by omega) l).reject ⟨l,d⟩
  by_cases u:x≤3*a
  · by_cases e:x=3*a
    · subst x
      have h:Room a c (3*a+1) P:=by
        refine ⟨p.f.toReady,?_⟩
        intro y l' u';by_cases g:y=3*a
        · rwa [g]
        exact p.f.haveAt y l' (by omega)
      exact (CoastPass.zero s.toSize s.e h (by omega)).reject ⟨l,d⟩
    by_cases e':x=3*a-1
    · subst x;exact sealB b o ⟨l,d⟩
    by_cases t:2*a+k+2≤x
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a+k≤x)
      rw [Nat.add_assoc] at d l
      exact Narrow.Interior.low s p.f ((p.q 0 (by omega)).mpr (by omega))
        (mt (p.q _ (by omega)).mp (by omega)) ((p.q _ (by omega)).mpr (by omega))
        (by omega) (by omega) ⟨l,d⟩
    have e₀:cut a c (short a P) x=cut a c P x:=by
      funext z;apply propext
      exact ⟨fun q=>⟨q.1.1,q.2⟩,
        fun q=>⟨⟨q.1,by have :=p.top _ q.1;have :=q.2;unfold D at this;omega⟩,q.2⟩⟩
    exact (Interval.recursion.mp ((Wing.core s p).loss s.toSize s.e s.w)).2
      ⟨x,⟨l,by omega⟩,by rwa [e₀]⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  have :=(p.q _ (by omega)).mp l
  exact Wing.center s p (by omega) (by omega) l ⟨l,d⟩
#print axioms Wing.play
end
end Screen.Coast.GapPass
