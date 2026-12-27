import NearLineMiddleProtectedTwoUnique
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Clip (a c t : Nat) (P Q : Board) : Prop where
  pos : 0<t
  le : t≤k a c
  b : above a Q+1=above a P
  left : ∀ i, Left a c Q i ↔ Left a c P i ∧ i<t
  right : ∀ i, Right a c Q i ↔ Right a c P i ∧ t≤i

structure Trim (a c t : Nat) (P Q : Board) : Prop where
  b : above a Q+1=above a P
  left : ∀ i, Left a c Q i ↔ Left a c P i
  right : ∀ i, Right a c Q i ↔ Right a c P i ∧ i<t

theorem clip (s : Size a c) (l : 0<t) (r : t≤k a c) (p : P (a+t)) :
    Clip a c t P (cut a c P (a+t)) := by
  have := s.width;have := s.offset;have := show k a c<a by unfold k;omega
  refine ⟨l,r,dPop (by omega) (by omega) (by omega) p,?_,?_⟩
  · intro i;unfold Left;by_cases d : i<k a c
    · rw [bMove s (by omega) (by omega) (by omega) (by omega)]
      simp only [d,true_and];exact and_congr_right fun _=>by omega
    simp [d]
  intro i;unfold Right;by_cases d : i<c-1
  · rw [bMove s (by omega) (by omega) (by omega) (by unfold k;omega)]
    simp only [d,true_and];exact and_congr_right fun _=>by omega
  simp [d]

theorem trim (s : Size a c) (r : t<c-1) (p : P (a+(k a c+t))) :
    Trim a c t P (cut a c P (a+(k a c+t))) := by
  have := s.width;have := s.offset;have := show c-1<k a c by unfold k;omega
  have := show a+(k a c+t)<2*a by unfold k;omega
  refine ⟨dPop (by omega) (by omega) (by omega) p,?_,?_⟩
  · intro i;unfold Left;by_cases d : i<k a c
    · rw [bMove s (by omega) (by omega) (by omega) (by omega)]
      simp only [d,true_and];exact and_iff_left (by omega)
    simp [d]
  intro i;unfold Right;by_cases d : i<c-1
  · rw [bMove s (by omega) (by omega) (by omega) (by unfold k;omega)]
    simp only [d,true_and];exact and_congr_right fun _=>by omega
  simp [d]

theorem Clip.counts' (s : Size a c) (u : Clip a c t P Q) :
    L a c Q=T a P t ∧ F a c Q=V a c P t ∧ T a Q t=L a c Q ∧ V a c Q t=F a c Q := by
  have g := tAll (P:=Q) u.le (fun _ h=>((u.left _).mp h).2)
  have d := vAll (P:=Q) (t:=t) s (fun _ h=>((u.right _).mp h).2)
  refine ⟨g.symm.trans (tEq u.le ?_),d.symm.trans (vEq s ?_),g,d⟩
  · intro i v;rw [u.left i];exact and_iff_left v
  intro i v;rw [u.right i];exact and_iff_left v

theorem Clip.first (u : Clip a c t P Q) (f : First a c Q b) : First a c P b := by
  obtain ⟨m,i⟩ := (u.left _).mp f.mem
  refine ⟨m,?_⟩
  intro y p; by_cases d : y<t
  · exact f.least _ ((u.left _).mpr ⟨p,d⟩)
  omega

theorem Trim.first (u : Trim a c t P Q) (f : First a c Q b) : First a c P b :=
  ⟨(u.left _).mp f.mem,fun _ p=>f.least _ ((u.left _).mpr p)⟩

theorem Trim.back (u : Trim a c t P Q) (f : First a c P b) : First a c Q b :=
  ⟨(u.left _).mpr f.mem,fun _ p=>f.least _ ((u.left _).mp p)⟩

#print axioms clip
#print axioms trim
end
end NearPass.Two
