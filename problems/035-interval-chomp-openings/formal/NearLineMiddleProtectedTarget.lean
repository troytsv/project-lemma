import NearLineMiddleProtectedParity
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Guarded Hall

theorem shieldResult (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Shield a c j (c-2) P) : Loss a c off P ↔ Shield.Balance a j P := by
  have := s.width;have := s.offset
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step : ∀ x, 2*a+(c-2)≤x → P x →
        (Loss a c off (cut a c P x) ↔ Shield.Balance a j (cut a c P x)) := by
      intro x d p
      have := u.bound x p;have := u.stop
      exact ih _ (e ▸ dropSize a c p (4*a) (by omega)) (u.retain s d) rfl
    constructor
    · intro p; apply Classical.byContradiction
      intro m;obtain ⟨x,d,q,h⟩ := u.respond s m
      exact done q ((step x d q).mpr h) p
    intro v
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    by_cases d : 2*a+(c-2)≤x
    · exact u.disturb s d p v ((step x d p).mp w)
    by_cases b : x<2*a
    · exact u.blockAB s ll hl (protectedLaw s ll hl hh) b p w
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤x)
    exact u.blockC s ll hl hh v.1 (i:=i) (by omega) w

theorem protectedTarget (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) : ProtectedTarget a c := by
  have := s.offset;have := s.even
  intro j P f l r b t h
  refine shieldResult s ll hl hh (j:=j) ⟨f,l,r,b,h,by omega,by omega,.inl rfl,?_⟩
  intro i v;exact iff_of_true (t i v) ⟨by omega,.inl rfl⟩

#print axioms protectedTarget
end
end NearPass
