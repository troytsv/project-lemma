module

public import Lemma038.StablePhysical
public import Lemma038.StablePlaneEdges

@[expose] public section

/-! Count four inward slots for a singleton and two for a triple.
The subtotal identity expands the private count from StableMultiplicity. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G}

private lemma subtotal (A : Finset G) (sub : A ⊆ sums S T) :
    2 * A.card + (A.filter fun z => (columns S T z).card = 3).card ≤
    (∑ z ∈ A, (columns S T z).card) + (A.filter fun z => (columns S T z).card = 1).card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z A hz ih =>
    have rest := ih (fun _ hy => sub (mem_insert_of_mem hy))
    obtain ⟨x,hx,i,hi,e⟩ := mem_sums.mp (sub (mem_insert_self z A))
    have pos : 0 < (columns S T z).card := by
      apply card_pos.mpr
      exact ⟨i, mem_columns.mpr ⟨hi, by rwa [sub_eq_iff_eq_add.mpr e.symm]⟩⟩
    have inc (r : ℕ) :
        ((insert z A).filter fun y => (columns S T y).card = r).card =
        (A.filter fun y => (columns S T y).card = r).card +
          (if (columns S T z).card = r then 1 else 0) := by
      have h : z ∉ A.filter fun y => (columns S T y).card = r :=
        fun hz' => hz (mem_filter.mp hz').1
      rw [filter_insert]
      by_cases p : (columns S T z).card = r
      · simp only [p, ↓reduceIte, card_insert_of_notMem h]
      · simp only [p, ↓reduceIte, Nat.add_zero]
    rw [inc 3, inc 1, sum_insert hz, card_insert_of_notMem hz]
    split <;> split <;> omega


theorem singleton_balance (ap : Free S) (ft : Free T) (n : T.card = 4) :
    2 * ((sums S T).card - 2 * S.card) + (layer S T 3).card ≤ (layer S T 1).card ∧
    2 * (layer S T 3).card ≤ (layer S T 1).card := by
  have b := subtotal (S := S) (T := T) (sums S T) (Subset.refl (sums S T))
  rw [total,n] at b
  have low := uniform_floor S T ap ft n
  have upper := (budgets ap ft n).1
  unfold layer at upper ⊢
  omega

lemma live_output {z : G} {r : ℕ} (hr : 0 < r) (w : (columns S T z).card = r) :
    z ∈ layer S T r := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (columns S T z).card by omega)
  obtain ⟨hi,hx⟩ := mem_columns.mp hi
  exact mem_filter.mpr ⟨mem_sums.mpr ⟨z-i,hx,i,hi,sub_add_cancel z i⟩,w⟩

private lemma both_pairs {x t a b : G} (sq : T = square t a b)
    (tri : (columns S T (x+t+a+b)).card = 3) :
    (x ∈ S ∨ x+b ∈ S) ∧ (x+a ∈ S ∨ x+a+b ∈ S) := by
  have small (u v : G) (sub : columns S T (x+t+a+b) ⊆ {u,v}) : False := by
    have w := card_le_card sub
    have k := card_insert_le u ({v} : Finset G)
    rw [card_singleton] at k
    omega
  constructor
  · by_contra hn
    apply small t (t+b)
    intro i hi
    obtain ⟨mem,row⟩ := mem_columns.mp hi
    rw [sq,square] at mem
    simp only [mem_insert,mem_singleton] at mem ⊢
    rcases mem with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact False.elim (hn (Or.inr (by rw [show x+t+a+b-(t+a) = x+b by abel] at row; exact row)))
    · exact Or.inr rfl
    · exact False.elim (hn (Or.inl (by rw [show x+t+a+b-(t+a+b) = x by abel] at row; exact row)))
  · by_contra hn
    apply small (t+a) (t+a+b)
    intro i hi
    obtain ⟨mem,row⟩ := mem_columns.mp hi
    rw [sq,square] at mem
    simp only [mem_insert,mem_singleton] at mem ⊢
    rcases mem with rfl|rfl|rfl|rfl
    · exact False.elim (hn (Or.inr (by rw [show x+i+a+b-i = x+a+b by abel] at row; exact row)))
    · exact Or.inl rfl
    · exact False.elim (hn (Or.inl (by rw [show x+t+a+b-(t+b) = x+a by abel] at row; exact row)))
    · exact Or.inr rfl

def places (S T : Finset G) : Finset (G × ℕ) :=
  (layer S T 1 ×ˢ range 4) ∪ (layer S T 3 ×ˢ range 2)

lemma place_card (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (places S T).card ≤ 5 * (layer S T 1).card := by
  unfold places
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_range,card_range]
  have q := (singleton_balance ap ft n).2
  omega

lemma place_of_change {x t a b : G} {i : ℕ} (sq : T = square t a b)
    (h : Four T t (t+a) (t+b) (t+a+b)) (e : x ∈ edges (edges S b) a) (lo : i < 4)
    (ok : i < 2 ∨ ¬ (x ∈ S ∨ x+b ∈ S) ∨ ¬ (x+a ∈ S ∨ x+a+b ∈ S)) :
    (x+t+a+b, i) ∈ places S T := by
  rcases (edge_odd sq h x).mp e with w|w
  · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨live_output (by decide) w,mem_range.mpr lo⟩))
  · have q := both_pairs sq w
    refine mem_union.mpr (Or.inr (mem_product.mpr ⟨live_output (by decide) w, mem_range.mpr ?_⟩))
    exact ok.resolve_right (fun ne => ne.elim (· q.1) (· q.2))

end AbelianFour.Stability.Recognition
