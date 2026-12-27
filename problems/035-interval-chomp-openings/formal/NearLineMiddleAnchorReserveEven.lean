import NearLineMiddleAnchorReserveCore
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Panel.endgame (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Panel a c r P) (o : r%2=0) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let Q := duo a c P (2*a-1) (2*a+(r-1))
  have last := f.high.high (z:=2*a-1) s (by omega) (by omega)
  have n : above a Q+1=above a P := by
    have g : above a Q=above a (cut a c P (2*a-1)) := cPop (by omega) (by omega)
    rw [g];exact dPop (by omega) (by omega) (by omega) last
  have b : H a c Q (r+1)+1=H a c P (r+1) :=
    popDrop (by omega) (by omega) last (fun z d v=>by
      unfold Q;rw [duoBefore (by omega) (by omega),and_iff_left (show z≠2*a+(r-1) by omega)])
  have := f.high.count (i:=r+1) s (by omega)
  have := f.count s
  have keep : ∀ z,a≤z → z<a+r → Q z := by
    intro z l d;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le l
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB z (by omega))
  have grid : ∀ z,2*a≤z → (Q z ↔ z<2*a+(r-1)) := by
    intro z d;unfold Q;rw [duoEq]
    by_cases v : z<3*a
    · rw [f.row _ d v];unfold D;omega
    exact iff_of_false (fun p=>by have := f.roof _ p.1;have w:=p.2.1;unfold D at w;omega) (by omega)
  apply done (survives ((f.lowC s (r-1) (by omega)).mpr (by omega)) (by omega) (by omega))
  apply oddEnd s ll hl hh (P:=Q) (m:=r-1) (t:=r+1)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,
    by omega,fun p=>p.1.2 (.inl rfl),keep _ (by omega) (by omega),keep _ (by omega) (by omega),
    (grid _ (by omega)).mpr (by omega),?_,by omega,?_,?_,?_,.inl (by omega)⟩
  · unfold U;rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+r by omega),
      bit0 (show ¬Q (a+r) from fun p=>f.gap (by omega) p.1.1),popfull keep];omega
  · intro i d u e;exact iff_of_true (keep _ (by omega) (by omega)) (keep _ (by omega) (by omega))
  · intro i d u e;rw [grid _ (by omega),grid _ (by omega)];omega
  intro z p;by_cases d : 2*a≤z
  · exact (grid _ d).mp p
  omega

theorem Panel.evenB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Panel a c r P) (o : r%2=0)
    (l : a+2≤z) (v : z<2*a) (p : P z) (w : z<a+r → (z-a)%2=0) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  by_cases low : z<a+(c-2)
  · have q := f.high.high (z:=a+2*(c-1)) s (by omega) (by omega)
    exact done (survives q (by omega) (by omega)) (anchor s ll hl hh
      (f.core s o p q (.inl ⟨l,low,rfl,rfl⟩) rfl (by omega)))
  by_cases mid : z<a+k a c
  · have q := f.high.high (z:=2*a-2) s (by omega) (by omega)
    exact done (survives q (by omega) (by omega)) (anchor s ll hl hh
      (f.core s o p q (.inr (.inr ⟨by omega,mid,rfl,rfl⟩)) rfl (by omega)))
  by_cases last : z=2*a-1
  · subst z;exact f.endgame s ll hl hh o
  have q := f.high.edge s
  have g := anchor s ll hl hh (f.core s o q p
    (.inr (.inl ⟨rfl,by omega,by omega,rfl⟩)) rfl (by omega))
  rw [swapped] at g
  exact done (survives q (by omega) (by omega)) g
end
end NearPass.Anchor.Reserve
