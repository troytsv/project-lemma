import NearLineMiddleRidgeTwoFour
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000


theorem Four.b0 (s : Size a c) (f : Four a c P) (z : Nat) (l : a≤z) (r : z<2*a) (u : z≠a+(c-2)) :
    P z := by have :=s.even;exact (f.row z l r).mpr u

theorem Four.pen (s : Size a c) (f : Four a c P) : won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a-2) (a+3)
  have pen:=f.b0 s (2*a-2) (by omega) (by omega) (by omega)
  have p:=f.b0 s (a+3) (by omega) (by omega) (by omega)
  have eq (z) (l : a≤z) (v : z<2*a) : Q z ↔ z≠a+(c-2) ∧ z≠2*a-2 ∧ z≠a+3 := by
    unfold Q;rw [duoBefore (by omega) (by omega),f.row z l v]
  have co (z) (l : 2*a≤z) : Q z ↔ z=2*a ∨ z=2*a+2 := by
    unfold Q;rw [duoEq,f.col _ l];unfold D;omega
  have n : above a Q+2=above a P :=duoCount pen p (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=f.ne s
  apply done (survives p (by omega) (by omega))
  refine (Table.shortRule s).two (P:=Q) (x:=c-3) ⟨duoFrame f.toFrame (by omega) (by omega),
    (eq _ (by omega) (by omega)).mpr (by omega),(eq _ (by omega) (by omega)).mpr (by omega),
    (co _ (by omega)).mpr (by omega),(co _ (by omega)).mpr (by omega),fun _ p l=>(co _ l).mp p⟩
    (by omega) ((eq _ (by omega) (by omega)).mpr (by omega))
    ((eq _ (by omega) (by omega)).mpr (by omega)) ?_ (by omega) (by omega) ?_ ?_
  · have n : H a c Q 2+1=2*a-(a+k a c+2) :=cutCount (x:=2*a-2) (by omega) (by omega)
      (fun z l v=>by rw [eq _ (by omega) v];omega)
    omega
  · exact popSingle (x:=2*a-1) (by omega) (by omega) ((eq _ (by omega) (by omega)).mpr (by omega))
      (fun z l u p=>by have :=(eq _ (by omega) u).mp p;omega)
  have n : U a Q (c-3)+1=a+(c-3)-a :=cutCount (x:=a+3) (by omega) (by omega)
    (fun z l v=>by rw [eq _ l (by omega)];omega)
  omega

theorem Four.last (s : Size a c) (f : Four a c P) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a-1) a
  have last:=f.b0 s (2*a-1) (by omega) (by omega) (by omega)
  have p:=f.b0 s a (by omega) (by omega) (by omega)
  have n : above a Q+2=above a P :=duoCount last p (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=f.ne s
  have eq (z) (l : a≤z) (v : z<2*a) : Q z ↔ z≠a+(c-2) ∧ z≠2*a-1 ∧ z≠a := by
    unfold Q;rw [duoBefore (by omega) (by omega),f.row z l v]
  have roof : ∀ z,Q z → z<2*a := by
    intro z p;by_cases t : z<2*a
    · exact t
    have :=(f.col _ (by omega)).mp p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  have fr : Frame a c Q:=duoFrame f.toFrame (by omega) (by omega)
  apply done (survives p (by omega) (by omega))
  apply ((common s).hall.pure fr roof).mpr
  refine ⟨by omega,classify s (lowLaw s) (Table.highRule s) fr ?_ ?_⟩
  · rintro i u ⟨w,g,⟨_,j,_,_,_⟩|⟨m,_⟩⟩
    · have n : U a Q i+1=a+i-a :=cutCount (x:=a) (by omega) (by omega)
        (by intro z l v;rw [eq _ l (by omega)];omega)
      have t : H a c Q i+1=2*a-(a+k a c+i) :=cutCount (x:=2*a-1) (by omega) (by omega)
        (by intro z l v;rw [eq _ (by omega) v];omega)
      omega
    have :=roof _ m;omega
  intro _ _ g
  exact g.middle (c-1) (by omega) (by unfold d;omega) ((eq _ (by omega) (by omega)).mpr (by omega))

theorem Four.origin (s : Size a c) (f : Four a c P) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a) (a+3)
  have q:=f.b0 s (a+3) (by omega) (by omega) (by omega)
  have eq (z) (h : 2*a≤z) : Q z ↔ z=2*a+2 ∨ z=3*a-1 := by
    unfold Q;rw [duoEq,f.col _ h];unfold D;omega
  have n : above a Q+1=above a P :=popDrop (by omega) (by omega) q (by
    intro z h v;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have := f.ne s
  have w :=(eq (2*a+2) (by omega)).mpr (by omega)
  have u :=(eq (3*a-1) (by omega)).mpr (by omega)
  apply done (survives q (by omega) (by omega))
  apply (Table.double s (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),
    fun z p=>by by_cases d : z<2*a;exact (by omega);have := (eq _ (by omega)).mp p;omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.b0 s _ (by omega) (by omega) (by omega)),
    fun p=>p.1.2 (.inl rfl)⟩).mpr
  refine .inr ⟨by omega,?_,?_,?_,2,⟨⟨by omega,w⟩,?_⟩,rfl,?_⟩
  · have g : Hall.L a c Q=1:=popSingle (by omega) (by omega) w (by intro z h v p;have :=(eq _ h).mp p;omega)
    omega
  · have g : F a c Q=1:=popSingle (by omega) (by omega) u (by intro z h v p;have :=(eq _ (by omega)).mp p;omega)
    omega
  · intro i l d g
    by_cases b : 2<i
    · have h : T a Q i=1 :=popSingle (by omega) (by omega) w (by intro z h v p;have :=(eq _ h).mp p;omega)
      omega
    have h : Two.V a c Q i=1 :=popSingle (by omega) (by omega) u (by intro z h v p;have :=(eq _ (by omega)).mp p;omega)
    omega
  · intro i p;have :=(eq _ (by omega)).mp p.2;omega
  intro i p;left;have :=(eq _ (by omega)).mp p.2;have :=p.1;omega

#print axioms Four.origin
#print axioms Four.last
end
end NearPass.Index.Cliff
