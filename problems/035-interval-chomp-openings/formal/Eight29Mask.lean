import Eight29Fits
namespace Eight29
open Interval
set_option maxHeartbeats 0

variable {x d h n:Nat} {P Q:Board} {v:Word}

theorem remains (d h e:Nat) (l:51≤e) (r:e≤57) :
    (remaining d h).testBit (e-51)=true ↔
    h.testBit (e-51)=true ∧ ¬(d+29≤e ∧ e≤d+50) := by
  unfold remaining
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
     show (127:Nat)=2^7-1 by decide, Nat.shiftLeft_eq,Nat.one_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  rw [Nat.add_sub_cancel]
  apply and_congr_right; intro _
  rw [Nat.lt_sub_iff_add_lt,Nat.sub_add_cancel l]
  omega

theorem mask.initial (h:Fits x P v) : mask x 1 127 P := by
  intro e l u _
  rw [show (127:Nat)=2^7-1 by decide,Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  refine ⟨?_,fun _=>by omega⟩
  intro _ z lt f a
  apply h.low _ f
  unfold D at a;omega

theorem mask.next (a:mask x d h Q) (same:agrees x d Q P)
    (keep:free (x+d)→P (x+d) ∨ d≥29) :
    mask x (d+1) h P := by
  intro e l u b
  rw [a e l u (by omega)]
  constructor
  · intro t z j f w
    by_cases p:z<x+d
    · exact (same z p).2 (t z p f w)
    have hz:z=x+d:=by omega
    subst z
    exact (keep f).resolve_right (by unfold D at w;omega)
  · intro t z j f w
    exact (same z j).1 (t z (by omega) f w)

theorem mask.erase (a:mask x d h Q) (same:agrees x d Q P)
    (f:free (x+d)) (p:¬P (x+d)) :
    mask x (d+1) (remaining d h) P := by
  intro e l u b
  rw [remains d h e l u,a e l u (by omega)]
  constructor
  · rintro ⟨t,r⟩ z j fz w
    have lt:z<x+d := by unfold D at w; omega
    exact (same z lt).2 (t z lt fz w)
  · intro t
    refine ⟨fun z j fz w=>(same z j).1 (t z (by omega) fz w),?_⟩
    intro r
    exact p (t (x+d) (by omega) f (by unfold D;omega))

end Eight29
