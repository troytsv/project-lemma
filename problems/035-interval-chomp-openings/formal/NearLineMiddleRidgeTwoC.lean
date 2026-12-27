import NearLineMiddleRidgeTwoFinal
namespace NearPass.Index
open Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem Ridge2.lastPair (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (front : Anchor.Gap.FrontLaw a c) (f : Ridge2 a c P)
    (l : 2*a+(c-2)≤x) (v : x≤2*a+k a c+1) (p : P x) :
    pair a c P x (3*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P x (3*a-1)
  have eq (z) (h : z<2*a+(c-2)) : Q z ↔ P z :=duoSame (by omega) (by omega) (by omega) (by omega)
  have roof (z) (p : Q z) : z<3*a-2 := by
    have :=f.cap s _ p.1.1
    have n : z≠3*a-2:=fun e=>f.y (e ▸ p.1.1)
    have :=p.1.2;have :=p.2;unfold D at *;omega
  apply both p f.x (by omega) (by omega) (by omega)
  apply Flat.win s sw front (P:=Q)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ j h=>(eq _ (by omega)).mpr (f.row _ j h),
    fun _ j h=>(eq _ h).trans (f.left _ j (by omega)),
    fun _ p l=>f.high _ p.1.1 l⟩,?_,fun p=>f.none p.1.1,roof⟩
  have d:=f.highParity s (j:=c-2) (by omega) (by omega)
  have m : pop Q (2*a+(c-2)) (3*a)+2=pop P (2*a+(c-2)) (3*a) :=
    duoCount p f.x (by omega) l (by omega) (by omega) (by omega) (by omega) c
  rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
    pop0 (l:=3*a-2) (r:=3*a) (by intro z j h p;have :=roof _ p;omega)] at m
  omega

theorem Ridge2.late (s : Size a c) (f : Ridge2 a c P)
    (l : 2*a+k a c+1<x) (v : x<3*a-1) (p : P x) :
    ¬goodAt a c off P x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have g : x≠2*a+k a c+2:=fun e=>f.two (e ▸ p)
  let Q:=duo a c P x (a+3)
  have edge (z) (j : 2*a≤z) (q : Q z) : z=2*a ∨ z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a := by
    have :=f.cap s _ q.1.1
    have n : z≠2*a+1:=fun e=>((f.left _ (by omega) (by omega)).mp (e ▸ q.1.1)) rfl
    have :=q.2;unfold D at *;omega
  refine refute (y:=a+3) ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply thirdLaw s (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,
    ⟨⟨(f.left _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨(f.left _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨f.x,by unfold D;omega⟩,by unfold D;omega⟩,edge,?_⟩
  · intro z j h;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ j h)];omega
  have m : pop Q (2*a+k a c+3) (3*a)+1=pop P (2*a+k a c+3) (3*a) := by
    apply popDrop (by omega) (by omega) p
    intro z j h;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have :=f.parity s (i:=3) (by omega) (by omega) rfl
  unfold Anchor.far
  rw [Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    pop0 (r:=2*a+k a c+3) (by intro z j h p;have :=edge _ (by omega) p;omega)]
  omega

#print axioms Ridge2.lastPair
#print axioms Ridge2.late
end
end NearPass.Index
