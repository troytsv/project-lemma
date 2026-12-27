import NearLineMiddleAnchorGapFrontSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.terminal (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Node a c l 0 P) (w : pairs P (a+1) (a+(c-3))) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.eb
  let Q := duo a c P (2*a-1) a
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  have e : above a Q+2=above a P := duoCount (f.last s) f.b0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  apply done (survives f.b0 (by omega) (by omega))
  change Loss a c off Q
  refine (hh.pure (P:=Q) g ?_).mpr ⟨by omega,Hall.classify s ll hl g ?_ ?_⟩
  · intro z p;have := f.roof z p.1.1;have := p.2;unfold D at this;omega
  · rintro i u ⟨e,n,⟨_,b0,d,_,_⟩|⟨q,_⟩⟩
    · have j : H a c Q i=2*a-1-(a+k a c+i) := by
        unfold H
        rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
          popfull (r:=2*a-1) (fun z j r => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
            ((f.high _ (by omega) (by omega)).mpr (by omega))),
          pop0 (l:=2*a-1) (fun z l u p => by have := p.1.2;unfold D at this;omega),Nat.add_zero]
      have m : U a Q i+1=U a P i :=
        popDrop (by omega) (by omega) f.b0 (fun z l r => by
          unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _ => by omega))
      have z : U a P i%2=1 :=
        oddFrom f.b0 (by omega) (w.sub (Nat.le_refl _) (by omega) rfl) (by omega)
      omega
    exact q.2 (by unfold D;omega)
  intro i u h
  have ne : ¬Q (a+k a c+0) := by
    intro p
    obtain ⟨r,_,_,odd,greater,_⟩ := h.minOdd
    have e : 0<i := by
      have g := h.farOdd
      by_cases m : i=0
      · subst i;rw [Nat.add_zero,pop0 (by intros;omega)] at g;omega
      omega
    have := greater 0 e p;omega
  have r : 1<i := by
    by_cases v : i≤1
    · have g := h.farOdd
      rw [pop0 (by intro z b u p;exact ne (by rwa [show a+k a c+0=z by omega]))] at g;omega
    omega
  have at1 : Q (a+1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  have at2 : Q (a+2) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b2
  obtain ⟨j,b,m,o,_,n⟩ := h.minOdd
  have j1 : j=1 := by
    by_cases z : 1<j
    · exact False.elim (m.2 1 z at1)
    omega
  have p := n (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.high _ (by omega) (by omega)).mpr (by omega)))
  have := LowC.oneAt at1 (l:=a) (r:=a+(c-1)) (by omega) (by omega) (by omega) (by omega) p at2
  omega

end
end NearPass.Anchor.Gap
