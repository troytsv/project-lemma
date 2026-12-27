import ArchSwitch
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
def Any (P : Pos) (l r : Nat) (d : Bool) : Prop :=
  d=true ↔ ∃ y, l≤y ∧ y<r ∧ P y

theorem stepLow {d : Bool} (u : Low P (2*a+(b+1)) r d) :
    Low P (2*a+b) r (if ink P (2*a+b) then odd b else d) := by
  intro y w z p q
  split
  · rename_i e
    have t : y=2*a+b := by
      apply Classical.byContradiction;intro k
      exact q _ (Nat.le_refl _) (by omega) (inkOn.mp e)
    rw [t,oddNat];omega
  rename_i e
  have t : y≠2*a+b := by rintro rfl;exact e (inkOn.mpr p)
  exact u y (by omega) z p (fun x h=>q x (by omega))

theorem stepHigh {d e : Bool} (t : Any P (2*a+k+(b+1)) r d)
    (u : High P (2*a+k+(b+1)) r e) (o : k%2=1) :
    High P (2*a+k+b) r (if ink P (2*a+k+b) && !d then odd b else e) := by
  intro y w z p q
  by_cases s : y=2*a+k+b
  · subst y
    have j : d=false := by
      cases h : d
      · rfl
      obtain ⟨x,h,f,l⟩:=t.mp h
      exact (q x (by omega) f l).elim
    rw [j,inkOn.mpr p]
    change _ = (odd b).toNat
    rw [oddNat];omega
  have j : d=true := t.mpr ⟨y,by omega,z,p⟩
  simp only [j,Bool.not_true,Bool.and_false, Bool.false_eq_true,ite_false]
  exact u y (by omega) z p q

theorem stepAny {d : Bool} (t : Any P (x+1) r d) (u : x<r) :
    Any P x r (d || ink P x) := by
  unfold Any at *
  rw [Bool.or_eq_true,t,inkOn]
  constructor
  · rintro (⟨y,w,g,j⟩|p)
    · exact ⟨y,by omega,g,j⟩
    exact ⟨x,Nat.le_refl x,u,p⟩
  rintro ⟨y,w,g,p⟩
  by_cases s : y=x
  · exact .inr (s ▸ p)
  exact .inl ⟨y,by omega,g,p⟩

theorem stepOdd {d : Bool} (t : d.toNat=pop P (x+1) r%2) (u : x<r) :
    (d != ink P x).toNat=pop P x r%2 := by
  rw [popFront P u,←inkNat]
  cases d <;> cases ink P x <;>simp at * <;>omega
#print axioms stepHigh
end
end Current.Wide.Arch

