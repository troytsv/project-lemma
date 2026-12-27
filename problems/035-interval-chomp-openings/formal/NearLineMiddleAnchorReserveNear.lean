import NearLineMiddleAnchorReserveFront
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem simple (s : Size a c) (tl : TwoRowsLaw a c)
    (f : Frame a c P) (roof : ∀ z,P z → z<3*a) (b : P a)
    (n : above a P%2=0) (e : T a P a%2=0)
    (row : ∀ i,i<k a c → (P (2*a+i) ↔ 0<i ∧ i<r)) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply (tl ⟨f,roof,b,fun g=>by have :=(row 0 (by omega)).mp g;omega⟩).mpr
  refine .inl ⟨n,e,?_⟩
  intro j p o
  have q := (row _ p.mem.1).mp p.mem.2
  have := p.least 1 ⟨by omega,(row _ (by omega)).mpr (by omega)⟩
  omega

theorem Panel.oddHigh (s : Size a c) (tl : TwoRowsLaw a c) (f : Panel a c r P)
    (o : r%2=1) (l : a+(c-2)≤i) (v : i<2*a) (p : P i) :
    pair a c P i (2*a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let Q := duo a c P i (2*a)
  have q : P (2*a) := (f.row _ (by omega) (by omega)).mpr (by omega)
  have n : above a Q+1=above a P := by
    have w : above a Q=above a (cut a c P i) := cPop (by omega) (by omega)
    rw [w];exact dPop (by omega) (by omega) v p
  have m : T a Q a+1=T a P a := by
    apply popDrop (by omega) (by omega) q
    intro z b d;unfold Q;rw [duoEq]
    apply and_congr_right;intro h
    have := (f.row _ b (by omega)).mp h;unfold D;omega
  have := f.count s;have := f.cnt s
  apply both p q (by omega) (by omega) (by omega)
  apply simple (P:=Q) (r:=r) s tl (duoFrame f.toFrame (by omega) (by omega)) _
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega)))
    (by omega) (by omega)
  · intro j t;unfold Q;rw [duoEq,f.row _ (by omega) (by omega)];unfold D;omega
  intro z g;have := f.roof _ g.1.1;have w:=g.2;unfold D at w;omega

theorem Panel.even0 (s : Size a c) (tl : TwoRowsLaw a c) (f : Panel a c r P)
    (o : r%2=0) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have p : P (2*a) := (f.row _ (by omega) (by omega)).mpr (by omega)
  have q : P (2*a+(r-1)) := (f.row _ (by omega) (by omega)).mpr (by omega)
  let Q := duo a c P (2*a) (2*a+(r-1))
  have n : above a Q=above a P := popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  have m : T a Q a+2=T a P a :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.count s;have := f.cnt s
  apply done (survives q (by omega) (by omega))
  apply simple (P:=Q) (r:=r-1) s tl (duoFrame f.toFrame (by omega) (by omega)) _
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega)))
    (by omega) (by omega)
  · intro i t;unfold Q;rw [duoEq,f.row _ (by omega) (by omega)];unfold D;omega
  intro z g;have := f.roof _ g.1.1;have w:=g.1.2;unfold D at w;omega

theorem Panel.evenC (s : Size a c) (ll : LowLaw a c) (f : Panel a c r P)
    (o : r%2=0) (l : 2*a<z) (v : z<2*a+r) (p : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have n : T a (cut a c P z) (c-2)+1=T a P (c-2) := dPop (by omega) (by omega) (by omega) p
  have := f.cnt s;have := f.count s
  have u : U a (cut a c P z) (c-2)=U a P (c-2) := cPop (by omega) (by omega)
  apply oneTest (t:=c-2) s ll (f.toFrame.keep (by omega))
    (survives ((f.row _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega))
    (survives (f.high.high s (by omega) (by omega)) (by omega) (by omega))
    (by omega) (by omega) (by omega)
  have e : H a c (cut a c P z) (c-2)=H a c P (c-2) := cPop (by omega) (by omega)
  rw [e,f.high.count s (by omega)];omega
end
end NearPass.Anchor.Reserve
