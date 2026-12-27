import NearLineMiddleProtectedTwoSafe
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Reach (a c : Nat) (P : Board) := ∃ x, a<x ∧ P x ∧ Valid a c (cut a c P x)

theorem follow (s : Size a c) (f : Rows a c P) (p : Valid a c P)
    (l : a<x) (q : P x) : ¬Valid a c (cut a c P x) := by
  have := s.width;have := s.offset;have := f.bound _ q
  by_cases h : 2*a≤x
  · intro g;have := changed s g;have := changed s p
    have m : T a (cut a c P x) a+1=T a P a := dPop (by omega) h (by omega) q
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  by_cases d : t≤k a c
  · exact (clip s (by omega) d q).safe s p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k a c≤t)
  exact (trim s (by unfold k at *;omega) q).safe s p

theorem viaReach (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (r : ∀ P, Rows a c P → Loss a c off P → ¬Valid a c P → Reach a c P) : TwoRowsLaw a c := by
  intro P f
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have step : ∀ x, a<x → P x → (Loss a c off (cut a c P x) ↔ Valid a c (cut a c P x)) :=
      fun x l p=>ih _ (e ▸ dropSize a c p _ (f.bound x p)) (f.keep l) rfl
    constructor
    · intro h;apply Classical.byContradiction
      intro m;obtain ⟨x,l,p,v⟩:=r P f h m
      exact done p ((step _ l p).mpr v) h
    intro g
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases t : x<a
    · exact free0 s ll hl f.toFrame f.zero f.gap _ t ⟨p,b⟩
    by_cases l : x=a
    · subst x;exact baseSafe s ll hl f g b
    exact follow s f g (by omega) p ((step _ (by omega) p).mp b)

#print axioms viaReach
end
end NearPass.Two
