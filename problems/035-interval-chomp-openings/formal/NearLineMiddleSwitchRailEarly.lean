import NearLineMiddleSwitchRailWide
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem quietLow (s : Size a c) (ll : LowLaw a c)
    (f : Frame a c P) (v : Stock a c P) (q : P (2*a))
    (b : U a P (c-2)%2=0) (l : a<z) (u : z<a+(c-2)) (p : P z)
    (e : pop P (2*a) (z+a)%2=1) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : U a (cut a c P z) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) u p
  apply oneTest (t:=c-2) s ll (f.keep (by omega))
    (survives q (by omega) (by omega)) (survives (v.high s (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)
  · unfold T
    rw [Gap.add _ (j:=z+a) (by omega) (by omega),
      pop0 (l:=z+a) (by intro i j r t; have := t.2; unfold D at this; omega)]
    rw [popEq (Q:=P) (fun i j r => ⟨fun g => g.1,fun g => survives g (by omega) (by omega)⟩)]
    omega
  have d : H a c (cut a c P z) (c-2)=H a c P (c-2) := cPop (by omega) (by omega)
  rw [d,v.count s (by omega)]
  omega

theorem Rise.zeroMove (s : Size a c) (ll : LowLaw a c) (f : Rise a c h y r P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  obtain ⟨b,j,m,o⟩ := shiftMin s (by omega) (by omega) (by omega)
    (f.shift s) f.guardB.1
  apply oddZero (t:=b+1) s ll f.toFrame (f.prefixB 0 (by omega)) (by omega) (by omega) _ _ ⟨_,by omega,m,o⟩
  · unfold U
    rw [firstBit (show P a from f.prefixB 0 (by omega)) (by omega),Gap.add _ (j:=a+b) (by omega) (by omega)]
    rw [pop0 (l:=a+1) (r:=a+b) (by
      intro z l v p
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      exact m.2 i (by omega) (survives p (by omega) (by omega))),
      popfull (l:=a+b) (by intro z l v; rw [show z=a+b by omega]; exact m.1.1)]
    omega
  rw [f.stock.count s (by omega)]
  omega

theorem Rise.cZero (s : Size a c) (hh : HallLaw a c) (f : Rise a c h y r P) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
  have n : above a (duo a c P (2*a) (a+2*(c-1)))+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := (f.counts s).2.1
  have b : ∀ z, duo a c P (2*a) (a+2*(c-1)) z → z<2*a+(c-3) := by
    intro z p; have := f.roof z p.1.1
    have g := p.2; have w := p.1.2; unfold D at g w
    by_cases hj : z<2*a+(c-3)
    · exact hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC j (by omega)).mp p.1.1; omega
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a) (a+2*(c-1)))
  refine hh.near (duoFrame f.toFrame (by omega) (by omega))
    (fun z p => by have := b _ p; omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega)))
    (fun d => d.1.2 (.inl rfl)) (by omega) ?_
  unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l _ p; have := b _ p; omega)]
  have o : pop (duo a c P (2*a) (a+2*(c-1))) (2*a) (2*a+(c-3))+1=
      pop P (2*a) (2*a+(c-3)) := popDrop (by omega) (by omega) ((f.lowC 0 (by omega)).mpr (by omega)) (fun z l v => by
        rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  rw [f.count s (by omega) (by omega)] at o;omega


theorem Rise.lowB (s : Size a c) (ll : LowLaw a c) (f : Rise a c h y r P)
    (p : P (a+i)) (e : i<c-2) :
    Hall.Answer a c (Family a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity

  by_cases m : i=0
  · subst i;exact .inl (f.zeroMove s ll)
  by_cases b : i<r ∧ i%2=0
  · by_cases t : r=h ∧ i=h-1
    · exact f.special s t.1 (.inl (by omega))
    have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inl ⟨h,y,_,f.trim s (by omega) (by omega) (by omega) (by omega)⟩)
  apply Or.inl
  apply quietLow s ll f.toFrame f.stock ((f.lowC 0 (by omega)).mpr (by omega)) (f.counts s).1 (by omega) (by omega) p
  rw [show a+i+a=2*a+i by omega,f.count s (by omega) (by omega)]
  omega
#print axioms Rise.lowB

end
end NearPass.Switch.Rails
