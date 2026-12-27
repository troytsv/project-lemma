import NearLineMiddleLowCPadHigh
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Pad.zero (s : Size a c) (ll : LowLaw a c) (u : Pad a c P) :
    ¬Loss a c off (cut a c P a) := by
  have := s.width;have := s.offset;have := s.even
  let Q := cut a c P a
  refine aMin (P:=Q) s ll (u.twin.1.keep (by omega)) 2 (by omega) (by omega) ?_
    (survives u.twin.2.2.1 (by omega) (by omega)) ?_ ?_
  · exact popSingle (by omega) (by omega) (show Q (a+1) from
      survives u.twin.2.2.1 (by omega) (by omega)) (by intro z b h t;unfold Q cut D at t; omega)
  · unfold H; rw [popfull (by
      intro z l r;exact survives (u.full z (by omega) r) (by unfold k at l;omega) (by omega))]
    unfold k;omega
  intro z t;have := twinBound s (by omega) u.twin z t.1;unfold Q cut D at t;omega

theorem Pad.second (s : Size a c) (ll : LowLaw a c) (u : Pad a c P) :
    ¬Loss a c off (cut a c P (2*a+2)) := by
  have := s.width;have := s.offset
  let Q := cut a c P (2*a+2)
  have n : U a Q (c-2)=U a P (c-2) := cPop (by omega) (by omega)
  have q : Q (2*a) := survives u.twin.2.2.2.1 (by omega) (by omega)
  have t : T a Q (c-2)=1 := by
    refine popSingle (by omega) (by omega) q ?_
    intro z b h p;have := u.twin.2.2.2.2.2 _ p.1 b;unfold Q cut D at p;omega
  have d : Q (2*a-1) := survives (u.full _ (by unfold k;omega) (by omega)) (by omega) (by omega)
  intro v; apply (recursion.mp v).2
  have := u.low
  exact ⟨c-2,(ll Q (u.twin.1.keep (by omega)) _ (by omega)).mpr
    ⟨by omega,by rw [lastH s d],.inr ⟨q,by rw [t],lastH s d,d⟩⟩⟩

theorem padGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Pad a c P) : Loss a c off P := by
  have := s.width;have := s.offset
  refine inductionOnBoard (Pad a c) ?_ u
  intro Q w
  have e := w.low
  have q : Q (2*a-2) := w.full _ (by unfold k;omega) (by omega)
  have g : AFree a c Q := by
    apply aQuiet s ll hl w.twin.1 w.twin.2.1
    intro x r h d
    by_cases k' : x=c-2
    · subst x;exact .inr (by rw [twinC s (by omega) (by omega) w.twin (by omega)])
    have := oneAt q (l:=a+k a c+x) (r:=2*a) (by unfold k;omega) (by omega)
      (by unfold k;omega) (by omega) h d;omega
  refine ⟨fun z p => by have := twinBound s (by omega) w.twin z p;omega,g,?_⟩
  intro x l p
  by_cases v : x=a
  · subst x;exact .inl (w.zero s ll)
  by_cases f : x=a+1 ∨ x=a+2 ∨ x=2*a
  · exact .inl (w.middle s ll hl hh f p)
  by_cases j : 2*a≤x
  · have := w.twin.2.2.2.2.2 x p j
    rw [show x=2*a+2 by omega];exact .inl (w.second s ll)
  by_cases d : a+(c-2)≤x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l;exact .inl (w.high s ll hl hh (by omega) (by omega) p)
  have ev : pop Q (a+3) (a+(c-2))%2=0 := by
    unfold U at e
    rw [Gap.add _ (j:=a+3) (by omega) (by omega),popfull (r:=a+3) (by
      intro z l r
      have : z=a ∨ z=a+1 ∨ z=a+2 := by omega
      rcases this with rfl|rfl|rfl
      · exact w.twin.2.1
      · exact w.twin.2.2.1
      exact w.two)] at e
    omega
  obtain ⟨y,b,t,m,ne⟩ := popOther (by omega) (by omega) p ev
  let R := duo a c Q x y
  have n : above a R+2=above a Q := duoCount p m (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have h : U a R (c-2)+2=U a Q (c-2) := duoCount p m (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := w.n
  have same (z : Nat) (hk : z≤a+2 ∨ a+k a c≤z) (r : z≤2*a+2) : R z ↔ Q z := by
    unfold k at hk;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have t' : Twin a c 2 R := ⟨duoFrame w.twin.1 l (by omega),
    (same _ (by omega) (by omega)).mpr w.twin.2.1,
    (same _ (by omega) (by omega)).mpr w.twin.2.2.1,
    (same _ (by unfold k;omega) (by omega)).mpr w.twin.2.2.2.1,
    (same _ (by unfold k;omega) (by omega)).mpr w.twin.2.2.2.2.1,
    fun z q => w.twin.2.2.2.2.2 z q.1.1⟩
  exact .inr ⟨_,survives m ne (by omega),show Pad a c R from ⟨t',
    (same _ (by omega) (by omega)).mpr w.two,fun t => w.three t.1.1,fun t => w.gap t.1.1,
    fun z l r => (same _ (.inr l) (by omega)).mpr (w.full _ l r),by omega,by omega⟩⟩

#print axioms padGood

end
end NearPass.LowC
