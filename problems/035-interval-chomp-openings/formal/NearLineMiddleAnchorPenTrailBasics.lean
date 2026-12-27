import NearLineMiddleAnchorPenTrailLow
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Regular (a c l t : Nat) (P : Board) extends Trail a c l t P where
  empty : ¬P (2*a+k a c+t)
  tail : pop P (2*a+t) (2*a+k a c+t)%2=0
  guard : P (2*a+k a c+1) → P (2*a+k a c+t-1) → P (2*a+k a c+t-2)
  start : t=2 → ¬P (2*a+k a c+1)

structure Alt (a c t : Nat) (P : Board) extends Trail a c 1 t P where
  head : P (2*a+t) ↔ P (2*a+t+1)
  tail : pop P (2*a+t) (2*a+k a c+1)%2=0
  near : P (2*a+k a c+1)
  tip : P (2*a+k a c+t)
  upper : pairs P (2*a+k a c+2) (2*a+k a c+t)

def UnitTrail (a c : Nat) (P : Board) := (∃ l t, Regular a c l t P) ∨ (∃ t, Alt a c t P)

theorem Trail.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Trail a c l t P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have p := f.get s (z:=a) (by omega) (by omega)
  apply Hall.classify s ll hl f.toFrame _ (fun _ _ => noHigh p)
  rintro i _ ⟨_,_,⟨_,_,_,m,o⟩|⟨_,_,_,l⟩⟩
  · exact m.2 0 (by omega) p
  exact f.last s l

theorem Trail.zero (s : Size a c) (ll : LowLaw a c) (f : Trail a c l t P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  refine oddZero s ll f.toFrame (f.get s (by omega) (by omega)) (t:=t) (by omega)
    (by omega) ?_ ?_ ⟨1,by omega,⟨survives (f.get s (by omega) (by omega)) (by omega) (by omega),?_⟩,rfl⟩
  · unfold U;rw [popfull (fun z b v => f.get s b (by omega))];omega
  · unfold H;rw [popSingle (by omega) (by omega) (f.get s (z:=a+k a c+t) (by omega) (by omega))
    (fun z j u p => by have := (f.row _ (by omega) u).mp p;omega)]
  intro j u p; have := p.2; unfold D at this;omega

theorem Trail.highReply (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Trail a c l t P)
    (d : t<y) (v : y<k a c+t) : won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have p := f.get s (z:=a+t) (by omega) (by omega)
  apply done (survives p (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+t))
  rw [swapped]
  refine ret s ll hl tl ol (f.back s (w:=t) (b:=l) (by omega) (by omega) (by omega)
    (by omega) f.ec (.inl ⟨rfl,.inl ⟨rfl,v⟩⟩) (.inl ⟨rfl,.inl (by omega)⟩) ?_)
  unfold F
  rw [pop0 (by
    intro z j u p; have := f.bound _ p.1.1;have := p.1.2;have := p.2;unfold D at *;omega)]

theorem Trail.noZero (s : Size a c) (tl : TwoRowsLaw a c) (f : Trail a c l t P)
    (n : P (2*a+k a c+t) → P (2*a+t) → P (2*a+t+1)) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  let Q := cut a c P (2*a)
  have r : Rows a c Q := ⟨f.toFrame.keep (by omega),fun z q => f.roof s _ q.1,
    survives (f.get s (by omega) (by omega)) (by omega) (by omega),fun p => p.2 (.inl rfl)⟩
  intro e
  have o : above a Q=above a P := cPop (by omega) (by omega)
  rcases (tl r).mp e with h|⟨_,g,_,v,_⟩
  · have := h.evenB;have := f.eb s;omega
  obtain ⟨b,p,m⟩ := leftMax (show L a c Q ≠ 0 by omega)
  have u : t≤b := by
    by_cases j : b<t
    · rw [←tAll (t:=t) (by omega) (fun i r => Nat.lt_of_le_of_lt (m _ r) j)] at g
      have n : T a Q t+1=T a P t := dPop (by omega) (by omega) (by omega) f.origin
      have := f.ec;omega
    omega
  have j := p.1
  have z := v b (by omega) (by omega)
  have e1 : T a Q b%2=0 := by
    rw [←tAll (t:=b+1) (by omega) (fun i r => Nat.lt_succ_of_le (m _ r))] at g
    unfold T at *
    rw [←Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+b by omega),bit1 p.2] at g
    omega
  obtain ⟨i,z',v'⟩ := vPoint s (show V a c Q b≠0 by have := z e1; omega)
  have d := f.bound _ z'.2.1
  have x : i=t := by omega
  have y : b=t := by omega
  subst i;subst b
  have q : Q (2*a+(t+1)) := by
    rw [←Nat.add_assoc]
    exact survives (n z'.2.1 p.2.1) (by omega) (by omega)
  have := m _ ⟨by omega,q⟩; omega

end
end NearPass.Anchor.Pen
