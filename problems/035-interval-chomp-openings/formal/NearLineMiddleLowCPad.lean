import NearLineMiddleLowCShort
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Pad (a c : Nat) (P : Board) : Prop where
  twin : Twin a c 2 P
  two : P (a+2)
  three : ¬P (a+3)
  gap : ¬P (a+(c-3))
  full : ∀ z, a+k a c≤z → z<2*a → P z
  n : above a P%2=1
  low : U a P (c-2)%2=1

theorem alone (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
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


theorem aMin (s : Size a c) (ll : LowLaw a c) (f : Frame a c P) (x : Nat)
    (l : 2≤x) (r : x<c-1) (n : U a P x=1) (b : P (a+1))
    (h : H a c P x%2=1) (no : ∀ z, P z → z<2*a) : ¬Loss a c off P := by
  have := s.width;have := s.offset
  have min : MinB a P 1 := by
    refine ⟨b,?_⟩
    intro j d p; have := oneAt b (l:=a) (r:=a+x) (by omega) (by omega) (by omega) (by omega) n p; omega
  exact fun e => (recursion.mp e).2 ⟨x,(ll P f x r).mpr ⟨by omega,h,.inl
    ⟨pop0 (by intro z l _ p;have := no z p; omega),1,l,min,rfl⟩⟩⟩

theorem Pad.rule (s : Size a c) (ll : LowLaw a c) (u : Pad a c P)
    (l : c-2≤i) (v : i<a) :
    ¬Loss a c off (cut a c (duo a c P (a+i) (a+2)) a) := by
  have := s.width; have := s.offset; have := s.even
  let Q := cut a c (duo a c P (a+i) (a+2)) a
  have q : Q (a+1) := survives
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.twin.2.2.1) (by omega) (by omega)
  obtain ⟨x,w⟩ : ∃ x, (x=2 ∧ i<k a c+2) ∨ (x=3 ∧ k a c+3≤i) ∨ (x=4 ∧ i=k a c+2) := by
    by_cases r : i<k a c+2
    · exact ⟨2,by omega⟩
    by_cases m : k a c+3≤i
    · exact ⟨3,by omega⟩
    exact ⟨4,by omega⟩
  have km : k a c=a+1-c := rfl
  refine aMin s ll ((duoFrame u.twin.1 (by omega) (by omega)).keep (by omega))
    x (by omega) (by omega) ?_ q ?_ ?_
  · refine popSingle (by omega) (by omega) q ?_
    intro z b h t
    have j : z≠a+3 := fun e => u.three (e ▸ t.1.1.1)
    unfold Q duo cut D at t; omega
  · have m : ∀ z, a+k a c+x≤z → z<2*a → (Q z ↔ z≠a+i) := by
      intro z b h
      refine ⟨fun t e => t.1.1.2 (.inl e.symm),fun d =>
        survives (survives (survives (u.full _ (by omega) h) d (by omega))
          (by omega) (by omega)) (by omega) (by omega)⟩
    change H a c Q x%2=1
    unfold H
    by_cases t : k a c+x≤i
    · have := cutCount (x:=a+i) (by omega) (by omega) m;omega
    rw [popfull (by intro z b h;exact (m _ b h).mpr (by omega))];omega
  intro z t; have := twinBound s (by omega) u.twin z t.1.1.1
  unfold cut D at t;omega

end
end NearPass.LowC
