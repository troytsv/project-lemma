import DLGap
namespace Current.Delta
open Interval Fan
noncomputable section
variable {a c p i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

def canonical (a p : Nat) (P : Pos) (x : Nat) := x<top p+1 ∧ p<x ∨
  (x=p ∧ pop P p (upper a p)%2=0) ∨ ((x<p ∨ upper a p≤x) ∧ P x)

theorem Narrow.has (s : Narrow a p P) (x : Nat) :
    (P x → strip a p x) ∧ (filled a p P x → strip a p x) ∧ (canonical a p P x → ground a p x) := by
  have := s.even
  have i := s.inside x
  unfold strip ground at *
  unfold filled canonical
  unfold top at *
  split <;> (try split) <;> grind only

theorem Narrow.outside (s : Narrow a p P) (t : ¬zone (top p) (upper a p) x) :
    filled a p P x ↔ canonical a p P x := by
  have := s.even
  unfold zone top at t
  unfold filled canonical top
  unfold top at this
  split <;> (try split) <;> grind only

theorem Narrow.squeeze (s : Narrow a p P) :
    Twins a p (top p) (upper a p) (filled a p P) (canonical a p P) := by
  obtain ⟨_,lt,hi⟩ := s.even
  have w := s.wide;have l := s.lo
  refine ⟨by unfold top;omega,hi,fun _ t=>s.outside t,?_,?_,?_⟩
  · have f : pop (filled a p P) (top p) (upper a p)=upper a p-top p := by
      apply popfull
      intro z b h
      unfold top at b
      rw [filled,ite_eq_right (by omega),ite_eq_left (by omega)]
      trivial
    have g : pop (canonical a p P) (top p) (upper a p)=1 := by
      refine popSingle (x:=top p) (Nat.le_refl _) lt ?_ ?_
      · exact .inl ⟨Nat.lt_succ_self _,by unfold top;omega⟩
      intro z b h u;unfold canonical at u;unfold top at *;omega
    have := s.ae;rw [f,g]
    unfold top upper at *;omega
  · intro i j z l r n v
    have m := (s.has z).2.1 v
    unfold strip upper at m
    unfold zone at l r n;unfold top upper at l r n
    unfold D;omega
  intro i z g r y d
  refine ⟨top p,⟨Nat.le_refl _,lt⟩,?_,.inl ⟨Nat.lt_succ_self _,by unfold top;omega⟩⟩
  rw [filled,ite_eq_right (by unfold top;omega),ite_eq_left (by unfold top at *;omega)]
  trivial

end
end Current.Delta

