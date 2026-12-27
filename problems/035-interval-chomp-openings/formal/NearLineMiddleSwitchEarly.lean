import NearLineMiddleSwitchHarness
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.harness (s : Size a c) (f : Third a c h y r P) :
    Harness a c (h-2) P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  refine ⟨f.toFrame,f.prefixB 0 (by omega),⟨by omega,by omega,by omega⟩,f.shift s,
    ⟨f.guardB.1,by rw [show h-2+1=h-1 by omega];exact f.guardB.2⟩,?_,f.high,
    (f.lowC 0 (by omega)).mpr (by omega),?_,?_,?_,fun z p=>by have :=f.roof _ p;omega⟩
  · have j := (f.shift s).even (by omega)
    have g := f.mid.even (by omega)
    have e := f.endB.even (by omega)
    unfold U
    have b0 : P a := f.prefixB 0 (by omega)
    rw [firstBit b0 (by omega),
      Gap.add _ (j:=a+(h-2)) (by omega) (by omega),
      Gap.add _ (l:=a+(h-2)) (j:=a+h) (by omega) (by omega),
      popfull (l:=a+(h-2)) (by
        intro z j v
        rcases show z=a+(h-2) ∨ z=a+(h-1) by omega with rfl|rfl
        · exact f.guardB.1
        exact f.guardB.2),
      Gap.add _ (l:=a+h) (j:=a+(h+1)) (by omega) (by omega),
      pop0 (l:=a+h) (by intro z j v;rw [show z=a+h by omega];exact f.first),
      Gap.add _ (l:=a+(h+1)) (j:=a+(y-2)) (by omega) (by omega),
      Gap.add _ (l:=a+(y-2)) (j:=a+y) (by omega) (by omega),
      popfull (l:=a+(y-2)) (by
        intro z j v
        rcases show z=a+(y-2) ∨ z=a+(y-1) by omega with rfl|rfl
        · exact f.pre.1
        exact f.pre.2),
      Gap.add _ (l:=a+y) (j:=a+(y+1)) (by omega) (by omega),
      pop0 (l:=a+y) (by intro z j v;rw [show z=a+y by omega];exact f.second)]
    omega
  · intro i l v o
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,f.lowC _ (by omega),f.lowC _ (by omega)]; omega
  · intro i l v p; have := (f.lowC _ v).mp p; omega
  intro i j l p u q
  have := (f.lowC i (by omega)).mp p; have := f.offset j u q; omega

theorem Third.lowB (s : Size a c) (ll : LowLaw a c) (f : Third a c h y r P)
    (p : P (a+i)) (e : i<c-2) :
    Hall.Answer a c (Forms a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have j:=f.harness s
  by_cases m : i=0
  · subst i;exact .inl (j.zeroMove s ll)
  by_cases b : i<r ∧ i%2=0
  · by_cases t : r=h ∧ i=h-1
    · exact f.special s t.1 (.inl (by omega))
    have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inr (.inr ⟨h,y,_,f.trim s (by omega) (by omega) (by omega) (by omega)⟩))
  apply Or.inl
  apply lowAttack s ll f.toFrame f.high j.origin (j.low s) (by omega) (by omega) p
  rw [show a+i+a=2*a+i by omega,f.toPacket.count s (by omega) (by omega)]
  omega
#print axioms Third.lowB
end
end NearPass.Switch
