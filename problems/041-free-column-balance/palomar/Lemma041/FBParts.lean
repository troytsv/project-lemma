module

public import Lemma041.FBSmall
public import Lemma041.FBOrient
public import Lemma041.FBSeparate

@[expose] public section

namespace FreeBalance
open Finset
variable {α ι γ : Type*} [DecidableEq α]

theorem assemble [Finite ι] {s d : Finset α} {p : α} (ds : d ⊆ s) (hp : p ∈ d)
    {q t : ℕ} (mid : s.card ≤ 2 * q) (gap : t + 2 ≤ q)
    (room : 3 * t + 2 ≤ s.card) (ht : 0 < t)
    (sum : t + q < s.card) (fit : q ≤ t + 1 + d.card)
    (X : ι → Finset α) (sub : ∀ i, X i ⊆ s) (anti : ∀ i j, X i ⊆ X j → i = j)
    (le : ∀ i, (X i).card ≤ q) (miss : ∀ i, p ∉ X i → (X i).card + q < s.card) :
    ∃ L R, Parts s d p q t X L R := by
  let J := {i : ι // (X i).card ≤ t}
  obtain ⟨F, inj, spec⟩ :=
    extendSmall s p (ds hp) q t room ht gap sum (fun i : J => X i.val)
      (fun i => sub i.val) (fun i j e => Subtype.ext (anti i.val j.val e)) (fun i => i.property)
  have find (i : ι) : ∃ T ⊆ d, t < (X i).card →
      (insert p (X i)).card + T.card = q ∧ (p ∉ X i → p ∉ T) := by
    by_cases b : t < (X i).card
    · obtain ⟨T, g, sz, out⟩ := fill hp mid (le i) (miss i) (by omega)
      exact ⟨T,g,fun _ => ⟨sz,out⟩⟩
    · exact ⟨∅,empty_subset _,fun e => (b e).elim⟩
  choose T st avail using find
  let L (i : ι) := if h : (X i).card ≤ t then F ⟨i,h⟩ else insert p (X i)
  let R (i : ι) := if (X i).card ≤ t then ∅ else T i
  refine ⟨L,R,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    dsimp [L]
    split
    · exact (spec _).1
    · exact insert_subset (ds hp) (sub i)
  · intro i
    dsimp [R]
    split
    · exact empty_subset _
    · exact st i
  · intro i
    dsimp [L,R]
    by_cases a : (X i).card ≤ t
    · rw [dite_eq_left a, ite_eq_left a, card_empty, Nat.add_zero]
      exact (spec _).2.1
    · rw [dite_eq_right a, ite_eq_right a]
      exact (avail i (by omega)).1
  · intro i
    dsimp [L]
    split
    · rename_i hi
      exact (spec ⟨i,hi⟩).2.2.1
    · exact subset_insert p (X i)
  · intro i
    dsimp [L]
    split
    · exact (spec _).2.2.2
    · exact mem_insert_self ..
  · exact fun i h => ite_eq_left h
  · intro i h
    have a : ¬ (X i).card ≤ t := by omega
    dsimp [L,R]
    rw [dite_eq_right a, ite_eq_right a]
    exact ⟨rfl,(avail i h).2⟩
  · intro i j a b e
    dsimp [L] at e
    rw [dite_eq_left a,dite_eq_left b] at e
    exact congrArg Subtype.val (inj e)

end FreeBalance
