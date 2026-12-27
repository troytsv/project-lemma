import NearLineMiddleProtectedHingeRestore
import NearLineMiddleProtectedTarget
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

structure Relay (a c l w : Nat) (I : Mark) : Prop where
  keep : ∀ {P Q}, I P → (∀ z,Q z → P z) → I Q
  exchange : ∀ {P t i}, Panel a c l w t P → I P → c-2≤i → i<t → i%2=0 →
    Loss a c off (duo a c P (a+i) (3*a+w))
  high : ∀ {P t i}, Panel a c l w t P → I P → c-1+w<i → i≤a-3 →
    ¬Loss a c off (cut a c P (a+i))

theorem run (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pass : Relay a c l w I) (g : Shift a c l w P) (v : I P) : Loss a c off P := by
  have hh:=hallLaw s ll hl
  have ext : ExtendedELaw a c :=extendedE s ll hl hh
  have := s.width;have := s.offset;have := s.even
  refine inductionOnBoard (More a c l w I) ?_ ⟨_,g.panel s,v⟩
  rintro Q ⟨b,u,ok⟩
  have := u.rem;have := u.lo;have := u.lt;have := u.span;have := u.near;have := u.below
  obtain ⟨d,_,prev,n⟩ := u.ready s (by omega)
  have free := lowQuiet s ll hl u.toFrame (u.low 0 (by omega)) (fun _ => prev) n
  refine ⟨fun z p => by have := u.zone s _ p;unfold k at this;omega,free,?_⟩
  intro x h p
  by_cases j : 3*a≤x
  · by_cases y : x=3*a+w
    · subst x;refine .inl (done (survives (u.start (c-2) (by omega)) (by omega) (by omega)) ?_)
      change Loss a c off (duo a c Q (3*a+w) (a+(c-2)))
      rw [swapped];exact pass.exchange u ok (by omega) (by omega) (by omega)
    exact u.pairD s (fun _ e=>pass.keep ok e) p j y
  by_cases k' : 2*a≤x
  · exact .inl (nearPair s hh u.toFrame (u.zone s) u.even (u.ct s) k' (by omega) p d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases e : i<c-2
  · by_cases t : i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)
    · exact .inl (u.hit s ll (by omega) e p t)
    by_cases r : w<i
    · exact .inl (u.lock s ll hl hh (b:=c-2) p (.inl (by omega)))
    exact .inl (u.toE (b:=i) s ext p (u.low (i+1) (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intros;omega) (by omega))
  by_cases t : i<b ∧ i%2=0
  · exact .inl (done ⟨u.top,by unfold D;omega⟩ (pass.exchange u ok (by omega) t.1 t.2))
  by_cases r : i<c-1+w
  · exact u.pairB s (fun _ e=>pass.keep ok e) p (by omega) r (by omega)
  have ne : i≠c-1+w := fun m => u.hole (m ▸ p)
  by_cases y : i≤a-3
  · exact .inl (pass.high u ok (by omega) y)
  by_cases z : i=a-2
  · exact .inl (u.lock s ll hl hh (b:=c-3) p (.inr (by omega)))
  rw [show a+i=2*a-1 by omega];exact .inl (u.last s ll hl hh)

theorem singleLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : SingleLaw a c := by
  intro P l w u h
  have hh:=hallLaw s ll hl
  have pl:=protectedLaw s ll hl hh
  refine run s ll hl (I:=Alone a w) ⟨fun h e z p=>h z (e z p),?_,?_⟩ u h
  · intro Q t i v q b k e
    exact wideGood s ll hl hh pl (v.wide (v:=i) (x:=3*a+w) s q
      (v.start _ k) (.inl (by omega))).2.2
  intro Q t i v q b k
  have := s.offset;have := s.width
  have y:=v.wide (v:=t-1) (x:=2*a+(t-1)) s q (v.post _ b (by omega)) (.inr (by omega))
  exact done y.2.1 (wideGood s ll hl hh pl y.2.2)

#print axioms run
#print axioms singleLaw
end
end NearPass.Hinge
