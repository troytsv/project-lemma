module

public import Proof.Blades

@[expose] public section
namespace Thin.Square
open Zebra Finset

variable {m : ℕ} {V : Type} {e : V → V → Prop} {f : Fin m → V} {c : Bool}
variable {P : V → Prop} {S Q Y : Finset V} {b : V → V}

def Permit (e : V → V → Prop) (P : V → Prop) (S Q Y : Finset V) (b : V → V) :=
  ∀ u v w, P v → e u v → e v w → u≠w →
    v∈S ∨ u∈Q ∨ w∈Q ∨ (u∈Y ∧ w=b u) ∨ (w∈Y ∧ u=b w)

/-- An admitted neighbour can pay once on either side. A forced unordered
    pair can only be used once in the whole path or cycle. -/
theorem charge (hm : 5≤m) (t : IsPath e f) (z : c=true → Closes e f)
    (rule : Permit e P S Q Y b) :
    (used c f P).card ≤ S.card+2*Q.card+Y.card ∧
      ((used c f P).card = S.card+2*Q.card+Y.card →
        ∀ v∈S, ∃ i, interior c i ∧ f i=v) := by
  classical
  let U := used c f P
  let A := U.filter (fun i => f i∈S)
  let L := U.filter (fun i => f (prev i)∈Q)
  let R := U.filter (fun i => f (turn i)∈Q)
  let B := U.filter (fun i => ∃ v∈Y, Matches f i v (b v))
  have sub : U ⊆ A ∪ L ∪ R ∪ B := by
    intro i h
    obtain ⟨d,k⟩ := used_at.mp h
    obtain ⟨l,j⟩ := neighbors t z d
    have cut := rule _ _ _ k l j (fun e => distinct hm i (t.1 e))
    simp only [A,L,R,B,mem_union,mem_filter]
    rcases cut with a|a|a|⟨a,o⟩|⟨a,o⟩
    · exact .inl (.inl (.inl ⟨h,a⟩))
    · exact .inl (.inl (.inr ⟨h,a⟩))
    · exact .inl (.inr ⟨h,a⟩)
    · exact .inr ⟨h,_,a,.inl ⟨rfl,o⟩⟩
    exact .inr ⟨h,_,a,.inr ⟨rfl,o⟩⟩
  have nc := card_le_card sub
  have a := card_union_le A L
  have j := card_union_le (A ∪ L) R
  have k := card_union_le (A ∪ L ∪ R) B
  have l := injection_cost (f ∘ prev) (t.1.comp prev_inj) Q L (fun _ h => (mem_filter.mp h).2)
  have r := injection_cost (f ∘ turn) (t.1.comp turn_inj) Q R (fun _ h => (mem_filter.mp h).2)
  have y := pair_cost hm t Y b B (fun _ h => (mem_filter.mp h).2)
  have s := injection_cost f t.1 S A (fun _ h => (mem_filter.mp h).2)
  change U.card ≤ _ ∧ (U.card = _ → _)
  refine ⟨by omega,?_⟩
  intro tight v hv
  have every : A.image f = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p b
      obtain ⟨i,h,rfl⟩ := mem_image.mp b
      exact (mem_filter.mp h).2
    rw [card_image_of_injective _ t.1]
    omega
  obtain ⟨i,b,rfl⟩ := mem_image.mp (show v ∈ A.image f by rw [every];exact hv)
  exact ⟨i,(used_at.mp (mem_filter.mp b).1).1,rfl⟩

end Thin.Square
