module

public import Lemma034.Conjugate

@[expose] public section

namespace Chomp.Series
open Numbers Box
variable {S M N U V : Pool} {m F x y d j t a : Nat}

def Tail (S : Pool) (F : Nat) := ∀ t, F<t → S t

theorem strict_size (sub : ∀ i, V i → U i) (here : U a) (gone : ¬V a)
    (lt : a < t) : num t V < num t U := by
  have cut : num t (fun i => U i ∧ V i) = num t V :=
    same fun i _ => congrArg one (propext ⟨fun h => h.2,fun h => ⟨sub i h,h⟩⟩)
  have hitone : one (U a ∧ ¬V a) ≤ num t (fun i => U i ∧ ¬V i) :=
    piece lt (fun i => one (U i ∧ ¬V i))
  rw [hit ⟨here,gone⟩] at hitone
  have e := splitNum t U V
  omega

theorem losing_excludes (l : Losing S U) :
    ∀ z, safe U z → ¬Losing S (remove S U z) := by
  induction l with
  | node r ok _ ih =>
    intro z hz p
    obtain ⟨t,a,b⟩ := p.reply (ok z hz)
    exact ih z hz t a b

theorem decisive (g : Numerical S m) (b : ∀ i, U i → i<t) :
    Losing S U ↔ ¬∃ z, safe U z ∧ Losing S (remove S U z) := by
  refine ⟨fun l ⟨z,e,h⟩ => losing_excludes l _ e h,?_⟩
  generalize hn : num t U = n
  revert U
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U bd eq no
    apply Losing.make
    intro z safeZ
    apply Classical.byContradiction
    intro fail
    have small : num t (remove S U z) < num t U :=
      strict_size (fun _ h => h.1) safeZ.1
        (fun h => h.2 ⟨_,g.zero,by omega⟩) (bd _ safeZ.1)
    exact no ⟨z,safeZ,ih (num t (remove S U z)) (by omega) (U:=remove S U z)
      (fun i h => bd _ h.1) rfl fail⟩

def Win (S : Pool) (x : Nat) := safe S x ∧ Losing S (apery S x)

end Chomp.Series
