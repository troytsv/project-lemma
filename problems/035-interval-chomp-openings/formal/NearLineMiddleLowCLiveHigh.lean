import NearLineMiddleLowCLive
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Live.highB (s : Size a c) (sh : ShortLaw a c)
    (u : Live a c P) (l : a+(c-2)≤x) (r : x<2*a) (p : P x) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even; have km : k a c=a+1-c := rfl
  have := u.n;have := u.low
  by_cases j : x=2*a-1
  · have n : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) (by omega) p
    refine sh.last ⟨u.toFrame.keep (by omega),survives u.zero (by omega) (by omega),
      survives u.one (by omega) (by omega),
      survives ((u.high _ (by omega)).mpr (by omega)) (by omega) (by omega),
      survives ((u.high _ (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
      (by omega) (by intro t;exact t.2 (.inl j))
    intro z t b; have := (u.high _ b).mp t.1;unfold cut D at t;omega
  obtain ⟨y,h⟩ : ∃ y, (x<a+k a c+2 ∧ y=2*a-2) ∨ (a+k a c+2≤x ∧ y=a+(c-2)) := by
    by_cases t : x<a+k a c+2
    · exact ⟨2*a-2,by omega⟩
    exact ⟨a+(c-2),by omega⟩
  have q := (u.full y (by omega) (by omega)).mpr (by omega)
  let Q := duo a c P x y
  have m (z : Nat) (b : z<a+(c-2) ∨ z=2*a-1 ∨ z=2*a ∨ z=2*a+2) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have last := (m _ (by omega)).mpr (u.last s)
  have d : U a Q (c-2)=U a P (c-2) := popEq (fun z _ r => m z (.inl r))
  apply done (survives q (by omega) (by omega))
  refine sh.two (P:=Q) ⟨duoFrame u.toFrame (by omega) (by omega),
    (m _ (by omega)).mpr u.zero,(m _ (by omega)).mpr u.one,
    (m _ (by omega)).mpr ((u.high _ (by omega)).mpr (by omega)),
    (m _ (by omega)).mpr ((u.high _ (by omega)).mpr (by omega)),?_⟩
    (by omega) ((m _ (by omega)).mpr u.two) last ?_ (by omega) (by omega) (lastH s last) (by omega)
  · intro z t b;have := (u.high _ b).mp t.1.1;unfold Q duo cut D at t;omega
  obtain ⟨z,b,v⟩ : ∃ z, a+k a c+2≤z ∧ z<2*a ∧ (z=x ∨ z=y) := by
    rcases h with t|t
    · exact ⟨y,by omega⟩
    exact ⟨x,by omega⟩
  have o : pop Q (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) := by
    apply cutCount (x:=z) b v.1
    intro i e r;unfold Q; rw [duoBefore (by omega) (by omega),u.full _ (by omega) r];omega
  unfold H;omega

theorem liveGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sh : ShortLaw a c) (u : Live a c P) : Loss a c off P := by
  have := s.width;have := s.offset
  refine inductionOnBoard (Live a c) ?_ u
  intro Q w
  have h : ∀ z, Q z → z<2*a+k a c ∨ 3*a≤z ∧ z<3*a+k a c := by
    intro z p
    by_cases j : 2*a≤z
    · have := (w.high _ j).mp p;unfold k;omega
    omega
  have d : Q (2*a) := (w.high _ (by omega)).mpr (by omega)
  have g := lowQuiet s ll hl w.toFrame w.zero
    (fun _ => (w.full _ (by omega) (by omega)).mpr (by omega)) w.low
  refine ⟨fun z p => by have := h z p; unfold k at this;omega,g,?_⟩
  intro x l p
  by_cases j : 2*a≤x
  · by_cases e : x=3*a
    · subst x;exact .inl (w.takeD s ll hl hh)
    have := (w.high _ j).mp p
    exact .inl (nearPair s hh w.toFrame h w.n (by rw [w.ct s]) j (by omega) p d)
  by_cases v : a+(c-2)≤x
  · exact .inl (w.highB s sh v (by omega) p)
  by_cases b : x<a+3
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    refine .inl (hitLow s ll w.toFrame w.low (by omega) (lastH s (w.last s))
      (w.last s) (by omega) p w.one d ?_)
    by_cases e : i=0
    · exact .inl e
    right;unfold T;rw [popSingle (by omega) (by omega) d (by
      intro z l r p;have := (w.high _ l).mp p;omega)]
  by_cases other : ∃ y, a+3≤y ∧ y<a+(c-2) ∧ Q y ∧ y≠x
  · obtain ⟨y,o,v',q,ne⟩ := other
    exact .inr ⟨_,survives q ne (by omega),w.recur s (by omega) (by omega) p o v' q (Ne.symm ne)⟩
  have eq : Q (a+(c-3)) → x=a+(c-3) := fun q =>
    Classical.byContradiction fun ne => other ⟨_,by omega,by omega,q,by omega⟩
  refine .inl (done (show cut a c Q x (3*a) from ⟨(w.high _ (by omega)).mpr (by omega),by unfold D;omega⟩) ?_)
  change Loss a c off (duo a c Q x (3*a))
  rw [swapped]
  exact padGood s ll hl hh (w.toPad s (by omega) (by omega) p eq)

#print axioms liveGood

end
end NearPass.LowC
