import NearLineMiddleLowCShortSpec
import NearLineMiddleLowCBasic
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem twinBound (s : Size a c) (v : i≤2) (u : Twin a c i P)
    (z : Nat) (p : P z) : z<2*a+(c-2) := by
  have := s.offset
  by_cases h : z<2*a
  · omega
  have := u.2.2.2.2.2 _ p (by omega); omega

theorem twinC (_s : Size a c) (j : 0<i) (_v : i≤2) (u : Twin a c i P)
    (l : i<x) : T a P x=2 := by
  have lo := u.2.2.2.1; have hi := u.2.2.2.2.1
  unfold T
  rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
    popSingle (l:=2*a) (r:=2*a+i) (by omega) (by omega) lo (by
      intro z b d p; have := u.2.2.2.2.2 z p b; omega),
    popSingle (l:=2*a+i) (by omega) (by omega) hi (by
      intro z b d p; have := u.2.2.2.2.2 z p (by omega); omega)]

theorem twinHigh (s : Size a c) (hh : HallLaw a c) (j : 0<i) (v : i≤2) (u : Twin a c i P)
    (n : above a P%2=0) (l : 2*a≤x) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width; have := s.offset
  exact nearPair s hh u.1 (by intro z q; have := twinBound s v u z q; unfold k; omega)
    n (by rw [twinC s j v u (by omega)]) l (by have := twinBound s v u x p; omega) p u.2.2.2.1

theorem twinDrop (s : Size a c) (v : 1≤i) (u : Twin a c i P)
    (l : i<x) (r : x<a) : Twin a c i (cut a c P (a+x)) := by
  have := s.width
  exact ⟨u.1.keep (by omega),survives u.2.1 (by omega) (by omega),
    survives u.2.2.1 (by omega) (by omega),
    survives u.2.2.2.1 (by omega) (by omega),survives u.2.2.2.2.1 (by omega) (by omega),
    fun z q => u.2.2.2.2.2 z q.1⟩

theorem twinPair (s : Size a c) (v : 1≤i) (u : Twin a c i P) (n : above a P%2=0)
    (xl : i<x) (xr : x<a) (yl : i<y) (yr : y<a) (ne : x≠y)
    (p : P (a+x)) (q : P (a+y)) :
    Twin a c i (duo a c P (a+x) (a+y)) ∧ above a (duo a c P (a+x) (a+y))%2=0 := by
  have d : above a (duo a c P (a+x) (a+y))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  exact ⟨twinDrop s v (twinDrop s v u xl xr) yl yr,by omega⟩

theorem pure0 (s : Size a c) (hh : HallLaw a c) (f : Frame a c P)
    (v : ∀ z, P z → z<2*a+(c-2)) (n : above a P%2=0) (p : P a) :
    ¬Loss a c off (cut a c P a) := by
  have := s.width; have := s.offset
  have d : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) p
  have r : ∀ z, cut a c P a z → z<2*a := by
    intro z t; have := v _ t.1; unfold cut D at t; omega
  intro h; have := ((hh.pure (f.keep (Nat.le_refl a)) r).mp h).1; omega

theorem solo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Frame a c P) (v : ∀ z, P z → z≤2*a)
    (b : P a) (q : P (2*a)) (n : above a P%2=1) (last : ¬P (2*a-1))
    (fail : ¬Loss a c off (cut a c P a)) : Loss a c off P := by
  have := s.width; have := s.offset
  have g : AFree a c P := aQuiet s ll hl f b (fun _ _ _ h => False.elim (last h))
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

theorem lastTwo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Twin a c 2 P) (n : above a P%2=1) (w : ¬P (2*a-1)) :
    ¬Loss a c off P := by
  have := s.width; have := s.offset
  by_cases h : Loss a c off (cut a c P a)
  · exact done u.2.1 h
  have p := u.2.2.2.2.1
  apply done p
  apply solo s ll hl hh (u.1.keep (by omega)) _
    (survives u.2.1 (by omega) (by omega)) (survives u.2.2.2.1 (by omega) (by omega)) _
    (fun t => w t.1)
  · change ¬Loss a c off (duo a c P (2*a+2) a)
    rw [Rim.coverCut (by unfold D; omega)]; exact h
  rotate_left
  · rw [show above a (cut a c P (2*a+2))=above a P from cPop (by omega) (by omega)]; exact n
  intro z pi
  by_cases l : z<2*a
  · omega
  have := u.2.2.2.2.2 z pi.1 (by omega); unfold cut D at pi; omega

#print axioms lastTwo

end
end NearPass.LowC
