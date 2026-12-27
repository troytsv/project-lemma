import UpperPassTable
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem rebase (x : Nat) (l r : Nat) (b : l≤r) (h : ∀ i, l≤i → i<r → (P (x+i) ↔ Q i)) :
    pop P (x+l) (x+r) = pop Q l r := by
  induction b with
  | refl => rw [pop0 (by omega),pop0 (by omega)]
  | @step i v ih =>
    have e : bit P (x+i) = bit Q i := by unfold bit; rw [propext (h i v (by omega))]
    rw [Nat.add_succ,pop,pop,ih (by intro j u t; exact h _ u (by omega)),e,
      ite_eq_left (show l≤i from v),ite_eq_left (show x+l≤x+i from Nat.add_le_add_left v _)]

theorem Fresh.lastC (s : Fresh a c k m P) :
    midC a k (cut a c P (2*a-1)) =
    bit (board a c k P) 0 + bit (board a c k P) 1 + bit (board a c k P) 2 + N c (board a c k P) := by
  have := s.s.arith
  have e : pop (cut a c P (2*a-1)) (2*a+k+1) (3*a-1) = pop (board a c k P) 0 (c+1) := by
    rw [show 3*a-1=2*a+k+1+(c+1) by omega]
    apply rebase (2*a+k+1) 0 (c+1) (by omega)
    intro i l r
    unfold board slide cut initial hole D
    exact ⟨fun p => ⟨.inl (by omega),p.1⟩,fun p => ⟨p.2,by omega⟩⟩
  unfold midC N
  rw [popAdd _ (j:=3*a-1) (by omega) (by omega),e,pop0 (l:=3*a-1) (by
    intro t l r p; apply p.2; unfold D; omega),Nat.add_zero,
    popAdd _ (j:=3) (by omega) (by omega)]
  simp [pop]

theorem Fresh.lastD (s : Fresh a c k m P) :
    rowD a (cut a c P (2*a-1)) = Z a c (board a c k P) := by
  have := s.s.arith
  unfold rowD Z
  rw [popAdd _ (j:=3*a+k+3) (by omega) (by omega),pop0 (l:=3*a) (by
      intro t l r p; apply p.2; unfold D; omega),Nat.zero_add,
      popAdd _ (j:=4*a-1) (by omega) (by omega),pop0 (l:=4*a-1) (by
      intro t l r p; apply p.2; unfold D; omega),Nat.add_zero,
      show 3*a+k+3=2*a+k+1+(a+2) by omega,show 4*a-1=2*a+k+1+(a+c+1) by omega]
  apply rebase _ _ _ (by omega)
  intro i l r
  unfold board slide cut initial hole D
  exact ⟨fun p => ⟨.inr (by omega),p.1⟩,fun p => ⟨p.2,by omega⟩⟩

def tailMark (a c : Nat) (Q : Board) :=
  (bit Q 0 + bit Q 1 + bit Q 2 + N c Q)%2=0 ∧ Z a c Q%2=0

theorem Fresh.last (s : Fresh a c k m P) (f : Pass a c) :
    Lose a c (cut a c P (2*a-1)) ↔ tailMark a c (board a c k P) := by
  have := s.s.arith
  rw [s.tip.testAll f,EvenTip,s.tip.noAlarm,s.lastC,s.lastD,and_iff_right]
  · rfl
  rw [popfull (by intro t l r; exact ⟨s.wholeC t (by omega) r,by unfold D; omega⟩)]
  omega

#print axioms Fresh.last

end
end UpperPass
