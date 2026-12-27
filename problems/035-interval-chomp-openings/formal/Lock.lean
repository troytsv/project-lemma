import Truncated
namespace Screen
open Interval Layers
noncomputable section
variable {a c r m i b x y d n : Nat} {P Q : Board}

def below (a c m : Nat) :=
  ∀ P, earlier a c m P → ∀ x, x<base a m →
    (∀ j, P j → j<max (base a m) (x+2*a)) → goodAt a c off P x →
    ∃ i, slot m i ∧ x=4*a+i

/-- Only negative tests on the indicated interval. No winner need be found. -/
structure Tests (a c r m : Nat) : Prop where
  low : below a c m
  two : ∀ Q, Loss a c off (cut a c (seed a c m Q) (4*a+2)) →
    strip r m Q%2=1 ∧ ¬((Q r ∨ Q (r+1)) ∧ Q (r+2) ∧ Q (r+3))
  next : ∀ Q i, slot m i → 4≤i → Loss a c off (cut a c (seed a c m Q) (4*a+i)) →
    ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3)

theorem Tests.expose (g : Tests a c r m) (h : earlier a c m P)
    (v : x<base a m) (p : goodAt a c off P x) : ∃ i, slot m i ∧ x=4*a+i := by
  obtain ⟨R,w,d,k⟩ := finiteAttack h v p
  exact g.low R w x v d k

theorem Tests.gate (s : Params a c r m) (g : Tests a c r m) :
    Gate a c off (base a m) allPts (recognize a c m) (earlier a c m) where
  step _ h _ _ _ := Front.cutAt h (by omega)
  test P h := by
    change _ ↔ recognize a c m (fromA a m P)
    rw [recognizeAt s h]
    constructor
    · rintro (u|⟨x,q,t⟩)
      · exact False.elim u
      have v : x<base a m := by
        apply Nat.lt_of_not_ge; intro k
        exact q ⟨x-base a m,trivial,by omega⟩
      obtain ⟨i,j,rfl⟩ := g.expose h v t
      exact ⟨i,j,t⟩
    rintro ⟨i,v,t⟩
    right; refine ⟨_,?_,t⟩
    rintro ⟨j,_,e⟩
    have := (small s v).1
    omega

theorem Tests.veil (s : Params a c r m) (large : 6≤m) (g : Tests a c r m) :
    Veil a c r m (recognize a c m) := by
  refine ⟨s,large,?_,?_,?_⟩
  · intro P Q h
    apply exists_congr; intro i
    apply and_congr_right; intro v
    rw [agrees s v (seedFront s P) (seedFront s Q) (by
      intro j l u; rw [inSeed _ _ _ _ u,inSeed _ _ _ _ u,h j l u])]
  · rintro Q ⟨i,v,w⟩ _ z
    by_cases k : i=2
    · subst i; exact (g.two Q w).2 z
    exact (g.next Q i v (by unfold slot at v; omega) w).2.2.1 z.2.1
  rintro Q ⟨i,v,w⟩ e
  by_cases k : i=2
  · subst i; have := (g.two Q w).1; omega
  exact g.next Q i v (by unfold slot at v; omega) w

theorem shield (s : Params a c r m) (size : 6≤m) (l : 3*m≤r) (g : Tests a c r m) :
    Silent a c (Physical.Board a c) (base a m+Layers.wall a m) := by
  intro P h x u v
  have f : earlier a c m P := ⟨h.1,fun _ d => h.2.1 _ (by omega),h.2.2⟩
  have K := g.veil s size
  have F : Ready a c m (fromA a m P) :=
    Blocks.reduce (fullAfter (complete s) (by unfold base; omega)) h
  have n : ¬recognize a c m (fromA a m P) :=
    K.fresh (fun _ _ w => F.get (by have := K.coord; omega))
  obtain ⟨i,e,w⟩ := ((g.gate s).moves f n).mp v
  let σ : Pass a c := ⟨recognize a c m,by
    intro r' m' t
    have := t.eq; have := s.eq; have := s.length; have := t.length
    obtain rfl : r'=r := by omega
    obtain rfl : m'=m := by omega
    exact .inr ⟨l,K⟩⟩
  exact guarded σ s size F (by omega : i<Layers.wall a m) w.2

theorem rule (s : Params a c r m) (z : 10≤m) (l : 3*m≤r) (g : Tests a c r m)
    (x : Nat) : JournalSix.opening a c x ↔ forecast a c x := by
  have q := shield s (by omega) l g
  have := s.length; have := s.cm; have := s.em; have := s.a0
  rw [show base a m+Layers.wall a m=7*a+2*c-7 by unfold base Layers.wall; omega] at q
  exact Interval.wall a c (by omega) (by omega) (by omega) (by omega) q
    (consecutive a c (by omega) (by omega) (by omega) (by omega)) x

#print axioms shield
#print axioms rule

end
end Screen

