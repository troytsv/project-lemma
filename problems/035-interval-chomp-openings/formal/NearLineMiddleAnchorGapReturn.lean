import NearLineMiddleAnchorGapArc
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem returnArc (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Frame a c P)
    (roof : ∀ z, P z → z<2*a+k a c) (odd : b%2=1) (top : b<c-3)
    (start : b<w) (up : w≤c-2) (eb : above a P%2=0) (last : P (2*a-1))
    (row : ∀ i,i≤b → P (a+i)) (low : U a P w%2=0) (high : H a c P w%2=0)
    (mem : P (2*a+j)) (pos : 0<j) (bound : j<k a c)
    (origin : P (2*a))
    (left : ∀ i,i<b → P (2*a+i)) (t : b<j)
    (gap : ¬P (2*a+b)) (more : j=b+1 ∨ ¬P (2*a+(b+1)))
    (hole : j=w ∨ j=w-1 ∨ ¬P (2*a+w) ∨ ¬P (2*a+(w-1)))
    (d : Domino (duo a c P (2*a-1) (2*a+j)) (2*a+1) (2*a+k a c)) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (2*a-1) (2*a+j)
  have bp : ∀ i,i≤b → Q (a+i) := fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (row i v)
  have pre : ∀ i,i<b → Q (2*a+i) := fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (left i v)
  have orig : Q (2*a) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr origin
  have copy : ∀ z,Q z → z<2*a+k a c := fun z p=>roof _ p.1.1
  apply done (survives mem (by omega) (by omega))
  apply ret s ll hl tl ol (b:=b) (w:=w)
  refine ⟨duoFrame f (by omega) (by omega),fun z p=>by have := copy z p;omega,odd,start,up,
    ?_,fun p=>p.1.2 (.inl rfl),bp 0 (by omega),orig,bp _ (by omega),?_,?_,?_,?_,?_,?_⟩
  · unfold above;rw [cPop (by omega) (.inr (by omega))]
    have g : above a (cut a c P (2*a-1))+1=above a P := dPop (by omega) (by omega) (by omega) last
    unfold above at *;omega
  · intro i l u n
    obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show a≤i by omega);rw [Nat.add_assoc]
    exact iff_of_true (bp i (by omega)) (bp _ (by omega))
  · unfold U;rw [cPop (by omega) (.inr (by omega)),cPop (by omega) (.inr (by omega))];exact low
  · unfold H;rw [cPop (by omega) (.inr (by omega))]
    have g : H a c (cut a c P (2*a-1)) w+1=H a c P w :=
      dPop (by omega) (by omega) (by omega) last
    unfold H at *;omega
  · intro idx; apply splitDomino s odd top orig d (fun p=>gap p.1.1)
    · intro q;exact more.elim (fun z=>q.2 (.inl (by omega))) (fun n=>n q.1.1)
    · rcases hole with h|h|h|h
      · exact .inl (fun p=>p.2 (.inl (by omega)))
      · exact .inr (fun p=>p.2 (.inl (by omega)))
      · exact .inl (fun p=>h p.1.1)
      exact .inr (fun p=>h p.1.1)
    intro i l u n
    obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show 2*a≤i by omega);rw [Nat.add_assoc]
    exact iff_of_true (pre i (by omega)) (pre _ (by omega))
  · unfold F;rw [pop0 (fun z l _ p=>by have := copy z p;omega)]
  intro _ _ _ j r;have := copy _ r.2;omega

end
end NearPass.Anchor.Gap
