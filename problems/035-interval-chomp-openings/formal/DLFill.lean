import CFanTransport
import Layout
namespace Current.Delta
open Interval Fan
noncomputable section
variable {a c p i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

/-- After an X move. Only the first row, the W row, and the two top intervals remain. -/
def strip (a p x : Nat) := x<upper a p ∨ (a-3≤x ∧ x<a+p) ∨ (2*a-(p+3)≤x ∧ x<2*a+p)

structure Narrow (a p : Nat) (P : Pos) : Prop where
  lo : 4≤p
  wide : 4*p+14≤a
  ae : a%2=0
  pe : p%2=0
  inside : ∀ x, P x → strip a p x
  closed : ∀ x y, strip a p x → P y → D a (p+4) x y → P x
  hole : ∃ i, i<p ∧ ¬P i

def filled (a p : Nat) (P : Pos) (x : Nat) :=
  if x=p then pop P p (upper a p)%2=0
  else if p<x ∧ x<upper a p then True else P x

theorem Narrow.even (s : Narrow a p P) : (upper a p-p)%2=0 ∧ top p<upper a p ∧ upper a p≤a-3 := by
  have := s.ae;have := s.pe;have := s.wide;have := s.lo
  unfold top upper;omega

theorem Narrow.parity (s : Narrow a p P) :
    pop P p (upper a p)%2=pop (filled a p P) p (upper a p)%2 := by
  obtain ⟨d,f,_⟩ := s.even
  have u : p+1≤upper a p := by unfold top at f; omega
  have h : pop (filled a p P) (p+1) (upper a p)=upper a p-(p+1) := by
    apply popfull
    intro z l b
    unfold filled;split
    · omega
    rw [ite_eq_left (by omega)];trivial
  rw [Rim.popAdd (filled a p P) (j:=p+1) (by omega) u,h,Fan.popAdd _ (Nat.le_refl _),Fan.popSelf]
  unfold bit
  rw [show filled a p P p = (pop P p (upper a p)%2=0) by simp [filled]]
  split <;> omega

theorem endGap (lo : p≤r) (miss : ∃ j, zone p r j ∧ ¬P j) :
    ∃ j, zone p r j ∧ ¬P j ∧ ∀ i, j<i → i<r → P i := by
  induction r with
  | zero => obtain ⟨_,⟨_,v⟩,_⟩ := miss;omega
  | succ r ih =>
    have m : p≤r := by obtain ⟨_,⟨_,_⟩,_⟩ := miss;omega
    by_cases t : P r
    · obtain ⟨j,b,q,v⟩ := ih m (by
        obtain ⟨i,⟨u,h⟩,z⟩ := miss
        exact ⟨i,⟨u,by have : i≠r := by rintro rfl;contradiction
                       omega⟩,z⟩)
      refine ⟨j,⟨b.1,Nat.lt_succ_of_lt b.2⟩,q,?_⟩
      intro i f k
      by_cases y : i=r
      · rwa [y]
      exact v i f (by omega)
    exact ⟨r,⟨m,Nat.lt_succ_self _⟩,t,by intro;omega⟩

end
end Current.Delta

