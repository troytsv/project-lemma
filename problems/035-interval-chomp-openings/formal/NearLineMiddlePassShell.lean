import NearLineMiddlePassPairs
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Shell (a c y : Nat) (P : Board) : Prop where
  frame : Frame a c P
  bound : y≤c-4
  even : y%2=0
  absent : ¬P (a+y)
  last : ¬P (2*a-1)
  shape : ∀ z, P z → z<2*a+y
  left : pairs P a (a+y)
  right : pairs P (a+y+1) (a+(c-3))
  edge : pairs P (a+k a c) (2*a-1)
  row : pairs P (2*a) (2*a+y)
  count : above a P%2=0

theorem Shell.balance (s : Size a c) (b : Shell a c y P) :
    U a P (c-3)%2=0 ∧ pop P (a+(c-3)) (a+k a c)%2=0 := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have u : a+k a c+(c-2)=2*a-1 := by unfold k;omega
  have l := b.left.even (by omega)
  have r := b.right.even (by omega)
  have g := b.edge.even (by omega)
  have e := b.count
  unfold above at e
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-3)) (j:=a+k a c) (by omega) (by omega),
    Gap.add _ (l:=a+k a c) (j:=2*a-1) (by omega) (by omega),
    pop0 (l:=2*a-1) (by intro z d v p;exact b.last ((by omega : z=2*a-1) ▸ p))] at e
  have t : U a P (c-3)%2=0 := by
    unfold U
    rw [Gap.add _ (j:=a+y+1) (by omega) (by omega),pop,ite_eq_left (by omega),bit0 b.absent]
    omega
  exact ⟨t,by unfold U at t;omega⟩

theorem Shell.free (s : Size a c) (hl : HighLaw a c) (b : Shell a c y P) :
    Hall.AFree a c P := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have u : a+k a c+(c-2)=2*a-1 := by unfold k;omega
  apply Hall.classify s (lowLaw s) hl b.frame
  · rintro x j ⟨r,g,⟨_,v,l,m,t⟩|⟨_,_,_,p⟩⟩
    · have hv : y<v := by
        by_cases q : y≤v
        · exact Nat.lt_of_le_of_ne q (fun e=>b.absent (e.symm ▸ m.1))
        have k : P (a+(v-1)) := by
          rw [b.left _ (by omega) (by omega) (by omega),show a+(v-1)+1=a+v by omega]
          exact m.1
        exact False.elim (m.2 _ (by omega) k)
      have z : x%2=0 := by
        by_cases e : x%2=0
        · exact e
        have k := (b.right.sub (j:=a+x) (Nat.le_refl _) (by omega) rfl).even (by omega)
        unfold U at r
        rw [Gap.add _ (j:=a+y+1) (by omega) (by omega),
          pop0 (l:=a) (r:=a+y+1) (by
            intro z d t p
            exact m.2 (z-a) (by omega) (by rwa [Nat.add_sub_of_le d]))] at r
        omega
      have k := (b.edge.sub (i:=a+k a c+x) (by omega) (Nat.le_refl _) (by omega)).even (by omega)
      unfold H at g
      rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
        pop0 (l:=2*a-1) (by intro z d v p;exact b.last ((by omega : z=2*a-1) ▸ p))] at g
      omega
    exact b.last p
  intro x l h
  have z := h.farOdd
  have t := b.edge.even (by omega)
  have w := (b.balance s).1
  rcases h.test (c-3) (by omega) with e|e
  · omega
  have g : x<c-2 := by
    by_cases v : x=c-2
    · rw [v,u] at z;omega
    omega
  rw [pop0 (by intro d i j;omega)] at e
  omega

def ShellLaw (a c : Nat) := ∀ {y P}, Shell a c y P → Loss a c off P

end
end NearPass.Band
