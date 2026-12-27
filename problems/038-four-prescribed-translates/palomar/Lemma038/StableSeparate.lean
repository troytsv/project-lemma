module

public import Lemma038.StableRow

@[expose] public section

/-! A repeated nonzero difference either gives a full progression or
writes the four shifts as a translated rectangle. -/
namespace AbelianFour.Stability
open AbelianTriple

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}

theorem separate_of_not_rectangle (ft : Free T) (n : T.card = 4) (off : ¬ Rectangle T) :
    Separate T := by
  intro i hi j hj k hk l hl ij eq
  have diag : i+l = j+k := by
    rw [show i+l = i-j+j+l by abel,eq]; abel
  by_cases ik : i = k
  · subst k
    rw [add_comm j] at diag
    exact ⟨rfl,(add_left_cancel diag).symm⟩
  have jl : j ≠ l := by
    intro e
    subst l
    rw [add_comm j] at diag
    exact ik (add_right_cancel diag)
  have kl : k ≠ l := by
    intro e
    subst l
    rw [sub_self] at eq
    exact ij (sub_eq_zero.mp eq)
  have il : i ≠ l := by
    intro e
    subst l
    exact ij (ft _ hj _ hi _ hk diag.symm).1.symm
  have jk : j ≠ k := by
    intro e
    subst k
    exact ij (ft _ hi _ hj _ hl diag).1
  obtain ⟨w,h⟩ := four_extend n hi hj hk ij ik jk
  rcases h.cases l hl with e|e|e|e
  · exact (il e.symm).elim
  · exact (jl e.symm).elim
  · exact (kl e.symm).elim
  subst w
  exfalso
  apply off
  have corner : i+(j-i)+(k-i)=l := by
    calc
      _ = j+k-i := by abel
      _ = l := by rw [← diag]; abel
  refine ⟨i,j-i,k-i,?_,?_⟩
  · unfold square
    rw [corner,show i+(j-i)=j by abel,show i+(k-i)=k by abel]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    refine ⟨h.cases z,?_⟩
    rintro (rfl|rfl|rfl|rfl)
    · exact h.ha
    · exact h.hb
    · exact h.hc
    · exact h.hd
  · rw [corner,show i+(j-i)=j by abel,show i+(k-i)=k by abel]
    exact h

end AbelianFour.Stability
