module

public import Lemma038.FourForward

@[expose] public section

/-!
# Changes of the two row indicators

Use finite sets of starting labels for changes. The first changes account
for all rows, and the second are in bijection with sums of odd multiplicity.
The definition is valid even if the group is infinite.
-/
namespace AbelianFour.Stability
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G} {a b t x : G}

/-- The edge from x to x+a has exactly one end in S. -/
def edges (S : Finset G) (a : G) : Finset G :=
  (S ∪ S.image (fun y => y-a)).filter fun x => ¬ (x ∈ S ↔ x+a ∈ S)

lemma mem_edges : x ∈ edges S a ↔ ¬ (x ∈ S ↔ x+a ∈ S) := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_union]
  by_cases p : x ∈ S
  · exact .inl p
  have q : x+a ∈ S := by
    by_contra n
    exact h (iff_of_false p n)
  exact .inr (mem_image.mpr ⟨_, q, add_sub_cancel_right _ _⟩)

/-- A live row starts an edge or ends one. A change recovers its live end. -/
lemma rows_le_edges (ap : Free S) (b0 : b ≠ 0) : S.card ≤ (edges S b).card := by
  apply card_le_card_of_surjOn (fun y => if y ∈ S then y else y+b)
  intro x hx
  change x ∈ S at hx
  by_cases p : x+b ∈ S
  · have n := Grid.behind ap b0 hx p
    refine ⟨x-b, mem_edges.mpr ?_, by simp only [ite_eq_right n, sub_add_cancel]⟩
    rw [sub_add_cancel]
    exact fun h => n (h.mpr hx)
  · exact ⟨x,mem_edges.mpr (fun h => p (h.mp hx)),ite_eq_left hx⟩

-- Adapt the FourForward expansion, retaining odd counts instead of assuming equality.
private lemma add_column {i : G} (z : G) (hi : i ∉ T) :
    (columns S (insert i T) z).card =
      (if z-i ∈ S then 1 else 0) + (columns S T z).card := by
  unfold columns
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1), Nat.add_comm]
  · simp

lemma edge_odd (sq : T = square t a b) (h : Four T t (t+a) (t+b) (t+a+b)) (x : G) :
    x ∈ edges (edges S b) a ↔
    (columns S T (x+t+a+b)).card = 1 ∨ (columns S T (x+t+a+b)).card = 3 := by
  let z := x+t+a+b
  have count : (columns S T z).card = (if x+a+b ∈ S then 1 else 0) +
      ((if x+b ∈ S then 1 else 0) + ((if x+a ∈ S then 1 else 0) +
        ((if x ∈ S then 1 else 0) + 0))) := by
    rw [sq,square, add_column _ (by simp [h.ab,h.ac,h.ad]),
        add_column _ (by simp [h.bc,h.bd]), add_column _ (by simp [h.cd])]
    rw [← insert_empty_eq (t+a+b), add_column _ (notMem_empty _)]
    rw [show z-t=x+a+b by unfold z; abel, show z-(t+a)=x+b by unfold z; abel,
      show z-(t+b)=x+a by unfold z; abel, show z-(t+a+b)=x by unfold z; abel]
    simp [columns]
  rw [mem_edges, mem_edges, mem_edges, count]
  by_cases p : x ∈ S <;> by_cases q : x+a ∈ S <;> by_cases r : x+b ∈ S <;>
    by_cases s : x+a+b ∈ S <;> simp [p,q,r,s]

theorem edge_count (S : Finset G) (sq : T = square t a b)
    (h : Four T t (t+a) (t+b) (t+a+b)) :
    (edges (edges S b) a).card =
      ((sums S T).filter fun z => (columns S T z).card = 1).card +
      ((sums S T).filter fun z => (columns S T z).card = 3).card := by
  let A := (sums S T).filter fun z => (columns S T z).card = 1
  let B := (sums S T).filter fun z => (columns S T z).card = 3
  have d : Disjoint A B := by
    rw [disjoint_left]
    intro z p q
    have e := (mem_filter.mp p).2.symm.trans (mem_filter.mp q).2
    exact absurd e (by decide)
  have live (z : G) : z ∈ A ∪ B ↔ (columns S T z).card = 1 ∨ (columns S T z).card = 3 := by
    simp only [A,B,mem_union,mem_filter]
    refine ⟨fun h => h.imp And.right And.right, fun hz => ?_⟩
    have pos : 0 < (columns S T z).card := by omega
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨hi,hr⟩ := mem_columns.mp hi
    have mem := mem_sums.mpr (show ∃ x ∈ S, ∃ j ∈ T, x+j=z from
      ⟨_,hr,i,hi,sub_add_cancel _ _⟩)
    exact hz.imp (And.intro mem) (And.intro mem)
  change _ = A.card + B.card
  rw [← card_union_of_disjoint d]
  refine card_bij (fun x _ => x+t+a+b) ?_ ?_ ?_
  · exact fun x hx => (live _).mpr ((edge_odd sq h x).mp hx)
  · intro x _ y _ eq
    exact add_right_cancel (add_right_cancel (add_right_cancel eq))
  · intro z hz
    have e : z-b-a-t+t+a+b = z := by abel
    refine ⟨z-b-a-t,(edge_odd sq h _).mpr ?_,e⟩
    rw [e]
    exact (live _).mp hz

end AbelianFour.Stability
