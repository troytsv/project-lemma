import MiddlePassCrown
namespace MiddlePass
open Interval Rim
variable {a c : Nat}

theorem reduce (s : Size a c) (p : Prefix a c) (g : Crown a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) where
  below P h := by
    have := s.width;have := s.offset
    rw [←fanLaw s (crownLaw s p g) h]
    constructor
    · rintro (v | ⟨x,l,v⟩)
      · exact False.elim v
      by_cases e : x=move a true
      · exact .inl (e ▸ v)
      by_cases f : x=move a false
      · exact .inr (f ▸ v)
      exact False.elim (without s p h l e f v)
    rintro (v|v) <;> exact .inr ⟨_,by simp [move];omega,v⟩
  strip _ h _ u _ := .inr ⟨apex a,by have := s.width;have := s.offset;unfold apex;omega,
    frozenStrip s p h u⟩

#print axioms reduce
end MiddlePass
