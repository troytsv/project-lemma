import NearLineMiddleProtectedHolesCenter
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure AfterEnd (a c d : Nat) (Q : Board) : Prop extends Rows a c Q where
  boundD : d≤1
  first : pairs Q (2*a+2) (2*a+2*(c-1))
  early : ¬Q (2*a+1)
  central : pop Q (2*a+2*(c-1)) (2*a+k a c+d)%2=0
  link : Q (2*a+k a c+d) ↔ Q (2*a+k a c+2)
  gap1 : d=0 → ¬Q (2*a+k a c+1)
  tail : pairs Q (2*a+k a c+3) (3*a)
  parityB : above a Q%2=0

namespace AfterEnd
theorem evenC (s : Size a c) (u : AfterEnd a c d Q) : T a Q a%2=0 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.boundD
  have eq : k a c=a+1-c := rfl
  have n := u.tail.even (by omega)
  have e := u.first.even (by omega)
  have h := u.central
  have p : pop Q (2*a+k a c+d) (2*a+k a c+3)%2=0 := by
    have b : bit Q (2*a+k a c+d)=bit Q (2*a+k a c+2) := by unfold bit;rw [propext u.link]
    rw [pop,ite_eq_left (by omega),pop,ite_eq_left (by omega),pop,
      pop0 (by intro z l r;omega)]
    by_cases j : d=0
    · rw [ite_eq_left (by omega),bit0 (u.gap1 j)];subst d;rw [Nat.add_zero] at b;omega
    rw [ite_eq_right (by omega)];rw [show d=1 by omega] at b;omega
  unfold T
  rw [show 2*a+a=3*a by omega,Gap.add _ (j:=2*a+2) (by omega) (by omega),
    pop0 (r:=2*a+2) (by
      intro z l h p;rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl
      · exact u.gap p
      exact u.early p),
    Gap.add _ (j:=2*a+2*(c-1)) (by omega) (by omega),
    Gap.add _ (l:=2*a+2*(c-1)) (j:=2*a+k a c+d) (by omega) (by omega),
    Gap.add _ (l:=2*a+k a c+d) (j:=2*a+k a c+3) (by omega) (by omega)]
  omega

theorem valid (s : Size a c) (u : AfterEnd a c d Q) : Two.Valid a c Q := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.boundD
  have eq : k a c=a+1-c := rfl
  refine .inl ⟨u.parityB,u.evenC s,?_⟩
  intro b g o
  constructor
  · intro t l r p q
    have nt : 1<t := by
      by_cases m : t=1
      · subst t; unfold T at p;rw [pop0 (by intro z l r h;exact u.gap (by rwa [show 2*a=z by omega]))] at p;omega
      omega
    obtain ⟨j,h,d⟩ := Two.vPoint s (show Two.V a c Q t≠0 by omega)
    have := h.1
    by_cases m : t%2=0
    · have := (u.first.sub (Nat.le_refl _) (show 2*a+t≤2*a+2*(c-1) by omega)
        rfl).even (by omega)
      unfold T at p
      rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),pop0 (r:=2*a+2) (by
        intro z l h p;rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl
        · exact u.gap p
        exact u.early p)] at p
      omega
    have := (u.tail.sub (show 2*a+k a c+3≤2*a+k a c+t by omega)
      (Nat.le_refl _) (by omega)).even (by omega)
    unfold Two.V at q;omega
  rintro ⟨_,h,v⟩
  have := v.1
  have pos : 0<b := Nat.pos_of_ne_zero (fun e=>by subst b;exact u.gap g.mem.2)
  by_cases m : b=2
  · subst b
    have := v.uniq s h (show Two.Right a c Q d from ⟨by omega,u.link.mpr v.2⟩);omega
  have w : Q (2*a+k a c+(b-1)) := by
    rw [u.tail _ (by omega) (by omega) (by omega),show 2*a+k a c+(b-1)+1=2*a+k a c+b by omega]
    exact v.2
  have := v.uniq s h (show Two.Right a c Q (b-1) from ⟨by omega,w⟩);omega

end AfterEnd
#print axioms AfterEnd.valid
end
end NearPass.Band.Holes
