import NearLineMiddleRidgeOneTri
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Tri.next (s : Size a c) (u : Tri a c h P) (p : P x) (q : P y) (d : x≠y)
    (xl : a+4≤x) (xr : x<2*a-1) (yl : a+4≤y) (yr : y<2*a-1)
    (m : x<a+h ∧ y<a+h ∨ a+h≤x ∧ a+h≤y)
    (g : ∃ z,a+k a c+3≤z ∧ z<2*a-1 ∧ P z ∧ z≠x ∧ z≠y) :
    Tri a c h (duo a c P x y) := by
  have := s.width;have := s.offset;have := u.lo;have := u.hi
  have := u.n;have := u.u;have ke : k a c=a+1-c := rfl
  have n : above a (duo a c P x y)+2=above a P:=duoCount p q d
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  obtain ⟨z,l,r,j,w⟩:=g
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.hi,
    fun z l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low _ l r),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,fun _ h r p=>u.top _ h r p.1.1,
    ⟨z,l,r,(duoBefore (by omega) (by omega)).mpr ⟨j,w⟩⟩,by omega,?_,?_⟩
  · rcases m with ⟨a',b'⟩|⟨a',b'⟩
    · have v : U a (duo a c P x y) h+2=U a P h:=duoCount p q d (by omega) a'
        (by omega) b' (by omega) c
      omega
    have v : U a (duo a c P x y) h=U a P h:=popEq
      (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    omega
  intro w l;rw [duoEq,u.tail _ l];unfold D;omega

theorem Tri.jump (s : Size a c) (u : Tri a c h P)
    (xl : a+4≤x) (xr : x<2*a-1)
    (g : ¬∃ z,a+k a c+3≤z ∧ z<2*a-1 ∧ cut a c P x z) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  have f:=u.toFrame.keep (x:=x) (by omega)
  have b : cut a c P x (2*a-1):=survives u.last (by omega) (by omega)
  have z : cut a c P x (2*a):=survives ((u.tail _ (by omega)).mpr (by omega)) (by omega) (by omega)
  intro y;apply (recursion.mp y).2
  refine ⟨3,(lowLaw s _ f 3 (by omega)).mpr ?_⟩
  have n : U a (cut a c P x) 3=3 := by unfold U;rw [popfull
    (by intro w l r;exact survives (u.low _ l (by omega)) (by omega) (by omega))];omega
  have h : H a c (cut a c P x) 3=1:=popSingle (by omega) (by omega) b
    (by intro w l r v;have : ¬w<2*a-1 := fun d=>g ⟨w,l,d,v⟩;omega)
  have t : T a (cut a c P x) 3=1:=popSingle (by omega) (by omega) z
    (by intro w l r v;have := (u.tail _ l).mp v.1;omega)
  exact ⟨by omega,by omega,.inr ⟨z,by omega,h,b⟩⟩

#print axioms Tri.jump
end
end NearPass.Index
