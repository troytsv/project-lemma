module

public import Lemma030.Loss

@[expose] public section

/-! The three ordered extremal pairs, up to one common change of coordinates. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

def Fits (A B : Finset (ZMod p)) :=
  ∃ a u : ZMod p, u ≠ 0 ∧
    ((copy A a u = seed p ∧ copy B a u = upper p) ∨
     (copy A a u = upper p ∧ copy B a u = seed p) ∨
     (copy A a u = upper p ∧ copy B a u = upper p))

lemma copy_disjoint {X Y : Finset (ZMod p)} (h : Disjoint X Y) (a : ZMod p)
    {u : ZMod p} (hu : u ≠ 0) : Disjoint (copy X a u) (copy Y a u) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy0,he⟩ := mem_image.mp hy
  exact disjoint_left.mp h hx0 ((inj_move _ hu he) ▸ hy0)

lemma intermediate {X : Finset (ZMod p)} (h : seed p ⊆ X) (k : X ⊆ upper p) :
    X = seed p ∨ X = upper p := by
  by_cases e : (17 : ZMod p) ∈ X
  · exact .inr (Subset.antisymm k (insert_subset e h))
  · refine .inl (Subset.antisymm ?_ h)
    intro x hx
    exact (mem_insert.mp (k hx)).resolve_left (fun he => e (he ▸ hx))

local instance nineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

lemma fits_of_copy {A B : Finset (ZMod 19)} (a u : ZMod 19) (hu : u ≠ 0)
    (h : copy (centres A B) a u = seed 19)
    (k : (A ∪ B).card + 2*loss A B = 19) : Fits A B := by
  obtain ⟨h6,_,_,ho,h7,_⟩ := seed_facts
  have hs := copy_disjoint (avoids_union A B) a hu
  rw [copy_off _ _ hu,h] at hs
  have hsub : copy (A ∪ B) a u ⊆ upper 19 := by
    rw [← ho]
    exact fun _ hx => mem_compl.mpr (fun hy => disjoint_left.mp hs hy hx)
  have he : loss A B = 6 := by
    rw [loss_eq _ _ (double_prime (by decide)),← copy_card _ a hu,h,h6]
  have hh : copy (A ∪ B) a u = upper 19 :=
    eq_of_subset_of_card_le hsub (by rw [copy_card _ _ hu]; omega)
  rw [copy_union] at hh
  have ha : seed 19 ⊆ copy A a u := by
    rw [← h]
    exact image_mono _ ((centres_sub A B).trans inter_subset_left)
  have hb : seed 19 ⊆ copy B a u := by
    rw [← h]
    exact image_mono _ ((centres_sub A B).trans inter_subset_right)
  have hA := intermediate ha (by rw [← hh]; exact subset_union_left)
  have hB := intermediate hb (by rw [← hh]; exact subset_union_right)
  refine ⟨a,u,hu,?_⟩
  rcases hA with e|e <;> rcases hB with f|f
  · rw [e,f,union_idempotent] at hh
    rw [hh] at h6
    omega
  · exact .inl ⟨e,f⟩
  · exact .inr (.inl ⟨e,f⟩)
  · exact .inr (.inr ⟨e,f⟩)

lemma ordered_checks :
    ((seed 19 ∪ upper 19).card + 2*loss (seed 19) (upper 19) = 19) ∧
    ((upper 19 ∪ seed 19).card + 2*loss (upper 19) (seed 19) = 19) ∧
    ((upper 19 ∪ upper 19).card + 2*loss (upper 19) (upper 19) = 19) := by
  decide +kernel

theorem pair_equality (he : 5 ≤ loss A B) :
    (A ∪ B).card + 2*loss A B = p ↔ p = 19 ∧ Fits A B := by
  constructor
  · intro h
    have hp := p_card (centres A B)
    have hc := loss_le A B
    have h2 := double_prime (p := p) (by omega)
    have hf := centres_free A B h2
    have hq := capacity A B
    have := growth hf (by omega)
    have := split_card (centres A B)
    obtain ⟨rfl,a,u,hu,hs⟩ := (reflection_equality (by omega) hf).mp (by omega)
    exact ⟨rfl,fits_of_copy a u hu hs h⟩
  · rintro ⟨rfl,a,u,hu,h⟩
    rw [← copy_loss _ _ a hu,← copy_card _ a hu,copy_union]
    rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
    · exact ordered_checks.1
    · exact ordered_checks.2.1
    · exact ordered_checks.2.2

end Reflection
