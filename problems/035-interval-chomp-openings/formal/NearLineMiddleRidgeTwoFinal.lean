import NearLineMiddleRidgeTwoLow
import NearLineMiddleRidgeOneShort
import NearLineMiddleRidgeOneLast
import NearLineMiddlePassThird
namespace NearPass.Index
open Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem Ridge2.highParity (s : Size a c) (f : Ridge2 a c P)
    (l : 2≤j) (v : j≤k a c) : pop P (2*a+j) (3*a)%2=j%2 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have d:=f.farEven s
  unfold F at d
  rw [Gap.add _ (j:=2*a+k a c) (by omega) (by omega),
    popfull (r:=2*a+k a c) (fun _ l h=>(f.left _ (by omega) h).mpr (by omega))]
  omega

theorem Ridge2.penultimate (s : Size a c) (f : Ridge2 a c P) :
    pair a c P (2*a-2) (3*a+k a c+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a-2) (3*a+k a c+1)
  have eq (z) (l : 2*a≤z) (h : z<3*a-2) : Q z ↔ P z :=duoSame (by omega) (by omega) (by omega) (by omega)
  have g : Loss a c off Q := by
    refine (Index.pen s).quiet (l:=1) ⟨⟨duoFrame f.toFrame (by omega) (by omega),
      by omega,by omega,rfl,?_,?_⟩,?_,fun _=>(eq _ (by omega) (by omega)).mpr
        ((f.left _ (by omega) (by omega)).mpr (by omega)),
      fun _ p=>False.elim (f.none p.1.1),?_⟩
    · intro i l;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ (by omega) (by omega))];omega
    · intro i l;rw [eq _ (by omega) (by omega),f.left _ (by omega) (by omega)];omega
    · rw [popEq (Q:=P) (fun _ j h=>eq _ (by omega) h)]
      have d:=f.highParity s (j:=c-3) (by omega) (by omega)
      rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
        popSingle (l:=3*a-2) (r:=3*a) (by omega) (by omega) f.x (by
          intro z l h p;have n : z≠3*a-2:=fun e=>f.y (e ▸ p);omega)] at d
      omega
    intro z p
    have :=f.cap s _ p.1.1
    have :=p.1.2;have :=p.2;unfold D at *;omega
  refine ⟨⟨⟨(f.rest _ (by omega)).mpr rfl,by unfold D;omega⟩,g⟩,
    survives (f.row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  unfold Q at g;rw [swapped] at g;exact g

theorem Ridge2.four (s : Size a c) (f : Ridge2 a c P) :
    ¬goodAt a c off P (2*a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine refute (y:=a+(c-2)) ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply Four.win s (P:=duo a c P (2*a+(c-3)) (a+(c-2)))
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_⟩
  · intro z l h;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ l h)];omega
  intro z l;rw [duoEq]
  by_cases t : z<2*a+k a c
  · rw [f.left _ l t];unfold D;omega
  constructor
  · intro p;have :=f.cap s _ p.1;unfold D at p;omega
  intro d;rw [show z=3*a-1 by omega];exact ⟨f.x,by unfold D;omega,by unfold D;omega⟩

#print axioms Ridge2.penultimate
#print axioms Ridge2.four
end
end NearPass.Index
