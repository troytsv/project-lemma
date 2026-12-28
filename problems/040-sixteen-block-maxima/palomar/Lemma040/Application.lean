module

public import Lemma040.Ambient

@[expose] public section

namespace Heavy.Global
open Finset Column
set_option autoImplicit false

/-- Direct physical interface. No counterexample class, prior exclusion,
permutation stability, or guessed list of exits is an input. -/
theorem physical (F : List Nat) (pages : List (List Op)) (A P : Family)
    (cert : Certified F pages)
    (sub : P ⊆ A) (points : ∀ S ∈ A, S ⊆ range 16)
    (pair : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (cap : (fours P).card ≤ 10) (chosen : fam F ⊆ fours P) (many : 7 ≤ (fours A).card) :
    (fam F).card = 6 ∧
    ((∃ (a : Nat → Nat) (d ell : Nat), 0 < d ∧
      180 * total a (range 16) + 420 * ell < 615 * d ∧
      (∀ S ∈ fam F, d ≤ total a S) ∧
      (∀ S ∈ P, 5 ≤ S.card → d ≤ total a S + ell) ∧
      6 * d + (∑ S ∈ (fours P \ fam F), (d - total a S)) ≤ ∑ S ∈ fam F, total a S) ∨
    ∃ (k : Kind) (e : Equiv.Perm Nat), (∃ p, Op.exit k p ∈ pages.flatten) ∧
      (∀ i, 16 ≤ i → e i = i) ∧ k ≠ .six1 ∧ k ≠ .six2 ∧
      fam k.model ⊆ send e (fours A) ∧
      (k ≠ .eight → (fours A).card = 7 ∧ send e (fours A) = fam k.model)) := by
  have ok := sound F pages cert
  constructor
  · rw [fam,List.toFinset_card_of_nodup (checkedRoot F ok.root.2).1,List.length_map,ok.root.1]
  have tagged : Tagged (fun k => ∃ p, Op.exit k p ∈ pages.flatten) pages.flatten :=
    fun _ p hp => ⟨p,hp⟩
  have occ : Ambient F A P := ⟨sub,points,pair,cap,chosen,many⟩
  rcases padded ok tagged occ with ⟨a,d,l,h⟩ | ⟨k,e,⟨mem,n₁,n₂,size⟩,fix,inside,eq⟩
  · exact Or.inl ⟨a,d,l,h.pos,h.strict,h.top,h.large,h.credit⟩
  · exact Or.inr ⟨k,e,mem,fix,n₁,n₂,inside,fun ne => ⟨size ne,eq ne⟩⟩

end Heavy.Global
