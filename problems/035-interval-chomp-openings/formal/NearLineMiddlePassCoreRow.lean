import NearLineMiddlePassSlice
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem Core.one (s : Size a c) (f : Core a c i P)
    (l : c-2≤t) (r : t<(c-2)+(c-1))
    (q : t%2=1 ∨ t=c-2 ∧ P (3*a-1)) :
    ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.even
  apply oddTail s f.toFrame f.fullB (f.before s (by omega) (by omega)) (f.before s (by omega) (by omega))
    (by omega) (by unfold k;omega)
  rcases q with g|⟨v,h⟩
  · exact (f.shortC s l r (by omega)).symm ▸ g
  rw [tally s (by unfold k;omega) (fun _ d u=> f.before s d (by omega))]
  unfold far k
  have z : cut a c P (a+t) (3*a-1) := ⟨h,by unfold D;omega⟩
  rw [popSingle (by omega) (by omega) z (by intro x j t p;have := p.2;unfold D at this;omega)]
  omega

theorem Core.veryLow (s : Size a c) (f : Core a c i P) (j : t<c-2)
    (u : t=0 ∨ t%2=1) : ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.even
  apply refute (y:=c-2)
  apply Wing.lowAttack s f.toFrame (f.row s _ (by omega) (by omega))
    (f.fullB _ (by omega) (by omega)) _ j (f.fullB _ (by omega) (by omega))
  · rcases u with n|n
    · exact .inr ⟨n,1,by omega,by omega,f.fullB _ (by omega) (by omega),rfl,by intro x l u;omega⟩
    left;unfold T;rw [popfull (fun _ l r=>f.before s l (by omega))];omega
  unfold U;rw [popfull (fun _ l r=>f.fullB _ l (by omega))];omega

theorem Core.tiny (s : Size a c) (f : Core a c i P)
    (l : 2≤t) (u : t<c-2) (e : t%2=0)
    (d : (P (3*a+(t-1)) ∧ pairs P (3*a) (3*a+t)) ∨ Domino P (3*a) (3*a+(t-1))) :
    ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have h : t≤k a c := by unfold k;omega
  have m : ∀ z, 2*a≤z → z<2*a+t → P z := fun _ j r=>f.before s j (by omega)
  by_cases o : far a c (cut a c P (a+t))%2=0
  · exact Burst.pass s ⟨f.toFrame,.inl (fun _ _ _=>f.fullB _ (by omega) (by omega)),
      l,u,e,fun _ j r=>f.fullB _ j (by omega),m,o⟩ d
  exact oddTail s f.toFrame f.fullB (m _ (by omega) (by omega)) (m _ (by omega) (by omega)) l h
    (by rw [tally s h m];omega)

theorem Core.skip (s : Size a c) (f : Core a c i P)
    (l : c-1≤t) (r : t<(c-2)+(c-1)) (e : t%2=0)
    (g : ¬P (3*a+(c-2))) (u : LowParity a c t P%2=0) :
    ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.even;have := f.long s
  exact refute (f.stepD s (by omega : c-2≤t) r e (by omega) (by omega : t-(c-1)≤c-1)
    (by omega) (f.fullD _ (by omega) (by omega) (by omega)) (.inr ⟨rfl,u,g⟩)).1

theorem Core.noB (s : Size a c) (f : Core a c i P)
    (low : ∀ t, 2≤t → t<c-2 → t%2=0 → ¬goodAt a c off P (a+t))
    (mid : ¬P (3*a-1) → ¬goodAt a c off P (a+(c-2)))
    (even : ∀ t, c-1<t → t<(c-2)+(c-1) → t%2=0 → ¬goodAt a c off P (a+t))
    (last : ¬goodAt a c off P (2*a-1)) (w : x<2*a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even
  by_cases l : x<a
  · exact fun h=>refute (repliesA s f.field f.base (fun _ j=>f.fullB _ (by omega) (by omega)) h.1 l) h
  by_cases d : x=2*a-1
  · exact d.symm ▸ last
  by_cases z : x=2*a-2
  · rw [z];exact refute (penultimate s f.field f.base (f.row s))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  by_cases n : t<c-2
  · by_cases j : t=0 ∨ t%2=1
    · exact f.veryLow s n j
    exact low t (by omega) n (by omega)
  by_cases k : t<(c-2)+(c-1)
  · by_cases g : t%2=1 ∨ t=c-2 ∧ P (3*a-1)
    · exact f.one s (by omega) k g
    by_cases m : t=c-2
    · subst t;exact mid (fun p=>g (.inr ⟨rfl,p⟩))
    exact even t (by omega) k (by omega)
  exact f.blocked s (by omega) (by omega)

#print axioms Core.noB

end
end NearPass.Fold
