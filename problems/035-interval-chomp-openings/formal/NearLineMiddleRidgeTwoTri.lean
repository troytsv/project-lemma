import NearLineMiddleRidgeOneBase
import NearLineMiddleLowCTwin
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



structure Tri (a c : Nat) (P : Board) : Prop extends Frame a c P where
  low : ∀ z,a≤z → z<a+3 → P z
  bp : pairs P (a+3) (a+(c-3))
  empty : ¬P (a+(c-3))
  high : ∀ z,a+c≤z → z<2*a → P z
  odd : above a P%2=1
  origin : P (2*a)
  no : ¬P (2*a+1)
  two : P (2*a+2)
  cp : pairs P (2*a+3) (2*a+(c-3))
  roof : ∀ z,P z → z<2*a+(c-3)

theorem single (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Frame a c P) (v : ∀ z, P z → z≤2*a)
    (b : P a) (q : P (2*a)) (n : above a P%2=1) (g : AFree a c P)
    (fail : ¬Loss a c off (cut a c P a)) : Loss a c off P := by
  have := s.width; have := s.offset
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,p,h⟩
  by_cases l : x<a
  · exact g x l ⟨p,h⟩
  by_cases e : x=a
  · subst x; exact fail h
  have w := v x p
  by_cases j : x=2*a
  · subst x
    have bd : ∀ z, cut a c P (2*a) z → z<2*a := by
      intro z pi; have := v z pi.1; unfold cut D at pi; omega
    have d : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
    have := ((hh.pure (f.keep (by omega)) bd).mp h).1; omega
  have t := survives (a:=a) (c:=c) (x:=x) q (by omega) (by omega)
  have k := duoFrame (x:=x) (y:=2*a) f (by omega) (by omega)
  have d : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) (by omega) p
  have d' : above a (duo a c P x (2*a))=above a (cut a c P x) := cPop (by omega) (by omega)
  have no : ¬duo a c P x (2*a) (2*a) := fun t => t.2 (.inl rfl)
  apply done t _ h
  refine (hh.pure k ?_).mpr ⟨by omega,free0 s ll hl k
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr b) no⟩
  intro z pi; have := v z pi.1.1; exact Nat.lt_of_le_of_ne this (fun e => no (e ▸ pi))



theorem Tri.oddLow (s : Size a c) (f : Tri a c P) : U a P (c-2)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.bp.even (by omega)
  unfold U;rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
    pop0 (l:=a+(c-3)) (by intro z l h;rw [show z=a+(c-3) by omega];exact f.empty),
    Gap.add _ (j:=a+3) (by omega) (by omega),popfull f.low];omega

theorem Tri.step (s : Size a c) (f : Tri a c P) (l : a+(c-2)≤x) (h : x<2*a) (p : P x) :
    pair a c P (a+2) x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (a+2) x
  have rk : ∀ z,Q z → z≤2*a := by
    intro z p;have := f.roof _ p.1.1;have :=p.1.2;unfold D at this
    have ne : z≠2*a+1 :=fun e=>f.no (e ▸ p.1.1)
    omega
  have same (z) (l : a≤z) (h : z≤2*a) : Q z ↔ P z ∧ z≠a+2 ∧ z≠x := duoBefore (by omega) (by omega)
  have p2:=f.low (a+2) (by omega) (by omega)
  have q0:Q a:=(same _ (by omega) (by omega)).mpr ⟨f.low _ (by omega) (by omega),by omega,by omega⟩
  have q1:Q (a+1):=(same _ (by omega) (by omega)).mpr ⟨f.low _ (by omega) (by omega),by omega,by omega⟩
  have top : above a Q+2=above a P :=duoCount p2 p (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have n : U a Q (c-2)+1=U a P (c-2) :=
    popDrop (by omega) (by omega) p2 (by intro z l h;rw [same _ l (by omega)];exact and_congr_right (fun _=>by omega))
  have := f.oddLow s;have :=f.odd
  have frm : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  refine both p2 p (by omega) (by omega) (by omega)
    (single s (lowLaw s) (Table.highRule s) (hallLaw s (lowLaw s) (Table.highRule s)) frm rk q0
      ((same _ (by omega) (by omega)).mpr ⟨f.origin,by omega,by omega⟩) (by change above a Q%2=1;omega) ?_ ?_)
  · apply LowC.aQuiet s (lowLaw s) (Table.highRule s) frm q0
    intro i v c1 last
    by_cases d : c-3≤i
    · left;unfold U at *
      have e : pop Q a (a+(c-2))=pop Q a (a+i) := by
        rw [Gap.add _ (j:=a+i) (by omega) (by omega),pop0 (l:=a+i) (by
          intro z l h p;rw [show z=a+(c-3) by omega] at p;exact f.empty p.1.1),Nat.add_zero]
      omega
    obtain ⟨z,h,z2,r⟩ : ∃ z,2*a-3≤z ∧ z<2*a-1 ∧ z≠x := by
      by_cases g : x=2*a-2
      · exact ⟨2*a-3,by omega,by omega,by omega⟩
      exact ⟨2*a-2,by omega,by omega,Ne.symm g⟩
    have :=LowC.oneAt (l:=a+k a c+i) (r:=2*a)
      ((same z (by omega) (by omega)).mpr ⟨f.high _ (by omega) (by omega),by omega,r⟩)
      (by omega) (by omega) (by omega) (by omega) c1 last
    omega
  by_cases m : x=2*a-1
  · apply oddZero (t:=3) s (lowLaw s) frm q0 (by omega) (by omega)
    · have d : pop Q a (a+3)+1=a+3-a := cutCount (by omega) (by omega)
        (x:=a+2) (by intro z l h;rw [same _ l (by omega), and_iff_right (f.low _ l h)];omega)
      unfold U;omega
    · have d : H a c Q 3+1=2*a-(a+k a c+3) := cutCount (by omega) (by omega)
        (x:=x) (by intro z l h;rw [same _ (by omega) (by omega),and_iff_right (f.high _ (by omega) h)];omega)
      omega
    exact ⟨1,by omega,⟨survives q1 (by omega) (by omega),fun i v p=>p.2 (.inl (by omega))⟩,rfl⟩
  have last : Q (2*a-1) :=(same _ (by omega) (by omega)).mpr ⟨f.high _ (by omega) (by omega),by omega,by omega⟩
  exact LowC.hitLow (i:=0) (x:=c-2) s (lowLaw s) frm (by change U a Q (c-2)%2=0;omega) (by omega) (Guarded.lastH s last) last
    (by omega) q0 q1 ((same _ (by omega) (by omega)).mpr ⟨f.origin,by omega,by omega⟩) (.inl rfl)

#print axioms Tri.step
end
end NearPass.Index.Cliff
