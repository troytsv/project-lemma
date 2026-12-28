module

public import Lemma039.Center

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {E : Type*} [DecidableEq E]

def Stable (τ : E → E) (S : Finset E) := ∀ a, τ a ∈ S ↔ a ∈ S

theorem stable_exists {τ : E → E} (hτ : Function.Involutive τ)
    (o : E) (ho : τ o = o) (S : Finset E) (hS : Stable τ S) (hos : o ∈ S)
    (n : ℕ) (hn : n ≤ S.card) : ∃ A ⊆ S, A.card = n ∧ Stable τ A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hi (x y : E) : τ x = y ↔ x = τ y := by
      rw [← hτ.injective.eq_iff (a := x) (b := τ y), hτ y]
    by_cases h₀ : n = S.card
    · exact ⟨S,Subset.rfl,h₀.symm,hS⟩
    by_cases h₁ : n+1 = S.card
    · refine ⟨S.erase o,erase_subset _ _,?_,?_⟩
      · rw [card_erase_of_mem hos]
        omega
      · intro a
        simp only [mem_erase,ne_eq, hi a o,ho,hS a]
    have hpos : 0 < (S.erase o).card := by rw [card_erase_of_mem hos]; omega
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    obtain ⟨hao,has⟩ := mem_erase.mp ha
    let R := (S.erase a).erase (τ a)
    have hR : R ⊂ S := by
      apply (ssubset_iff_of_subset ((erase_subset _ _).trans (erase_subset _ _))).mpr
      exact ⟨a,has, by simp⟩
    have hoR : o ∈ R := by
      have hne : τ a ≠ o := fun h => hao ((hi a o).mp h |>.trans ho)
      exact mem_erase.mpr ⟨hne.symm,mem_erase.mpr ⟨hao.symm,hos⟩⟩
    have hR' : Stable τ R := by
      intro u
      simp only [R,mem_erase,ne_eq,hτ.injective.eq_iff,hi u a,hS u]
      tauto
    have hc : n ≤ R.card := by
      have hcard := card_erase_of_mem has
      unfold R
      by_cases h : τ a ∈ S.erase a
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨A,hA,han,hea⟩ := ih R hR hR' hoR hc
    exact ⟨A,hA.trans hR.1,han,hea⟩

variable {m : ℕ} [NeZero m]

theorem phase_subset (m : ℕ) [NeZero m] (n : ℕ) (hn : n ≤ m^2) :
    ∃ A : Finset (H m), A.card = n ∧ Stable Neg.neg A := by
  obtain ⟨A,_,ha,hb⟩ := stable_exists (τ := Neg.neg) neg_neg 0 neg_zero
    (univ : Finset (H m)) (fun _ => by simp) (mem_univ _)
    n (by rw [card_univ,card_H]; exact hn)
  exact ⟨A,ha,hb⟩

variable {S : Finset (H m)}

def within (hs : Stable Neg.neg S) (a : ↥S) : ↥S :=
  ⟨-a.val, (hs a.val).mpr a.property⟩

omit [NeZero m] in
theorem within_involution (hs : Stable Neg.neg S) :
    Function.Involutive (within hs) := by
  intro a
  apply Subtype.ext
  exact neg_neg _

theorem subset_cancellation {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hT : Transversal T) (hs : Stable Neg.neg S) (a c : ↥S) :
    1/3 + rowMean m (fun b => K b a.val c.val) / width p -
        2*projection (within hs) a c/(3*width p) = target (symbols (↥S) T).card :=
  cancellation_injective hT (within hs) Subtype.val Subtype.val_injective (fun _ => rfl) a c

end LatinPhase
end
