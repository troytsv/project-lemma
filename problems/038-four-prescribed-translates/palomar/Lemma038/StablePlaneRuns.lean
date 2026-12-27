module

public import Lemma038.StablePlaneEdges
public import Lemma038.StablePlaneColor

@[expose] public section

/-!
# Two-sided counting on translation paths

Take four slots pointing inward from each change. If a live label has
no slot, both four-step walks from it stay live. The resulting nine-term
path is read with repetitions, including on a short cyclic orbit.
-/

namespace AbelianFour.Stability
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G} {a b t : G}

theorem four_per_change (X : Finset G) (a : G)
    (short : ∀ z : G, ¬ ∀ i : ℕ, i ≤ 8 → z+i•a ∈ X) :
    X.card ≤ 4 * (edges X a).card := by
  let slot (p : G × ℕ) := if p.1 ∈ X then p.1-p.2•a else p.1+a+p.2•a
  have cover : X.card ≤ (edges X a ×ˢ range 4).card := by
    apply card_le_card_of_surjOn slot
    intro x hx
    change x ∈ X at hx
    by_contra miss
    have walk (i : ℕ) (hi : i ≤ 4) : x+i•a ∈ X ∧ x-i•a ∈ X := by
      induction i with
      | zero => simp [hx]
      | succ i ih =>
        obtain ⟨p,q⟩ := ih (by omega)
        rw [succ_nsmul, ← add_assoc, ← sub_sub]
        constructor
        · by_contra n
          have change : x+i•a ∈ edges X a := mem_edges.mpr (fun h => n (h.mp p))
          apply miss
          refine ⟨(x+i•a,i),mem_product.mpr ⟨change,mem_range.mpr (by omega)⟩,?_⟩
          simp only [slot,ite_eq_left p,add_sub_cancel_right]
        · by_contra n
          have live : x-i•a-a+a ∈ X := by rwa [sub_add_cancel]
          have change : x-i•a-a ∈ edges X a := mem_edges.mpr (fun h => n (h.mpr live))
          apply miss
          refine ⟨(x-i•a-a,i),mem_product.mpr ⟨change,mem_range.mpr (by omega)⟩,?_⟩
          simp only [slot,ite_eq_right n,sub_add_cancel]
    apply short (x-(4:ℕ)•a)
    intro i hi
    by_cases p : i ≤ 4
    · have e : (4:ℕ)•a = (4-i)•a+i•a := by rw [← add_nsmul,Nat.sub_add_cancel p]
      rw [e, ← sub_sub, sub_add_cancel]
      exact (walk (4-i) (by omega)).2
    · have e : i•a = (4:ℕ)•a+(i-4)•a := by rw [← add_nsmul,Nat.add_sub_of_le (by omega)]
      rw [e, ← add_assoc, sub_add_cancel]
      exact (walk (i-4) (by omega)).1
  rwa [card_product,card_range,Nat.mul_comm] at cover

/-- At each of nine consecutive changes, color the position according to
which end of its b-edge is occupied. A monochromatic progression would
give three rows with a nonzero step, even if its endpoints coincide. -/
lemma no_nine (ap : Free S) (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0) (b z : G) :
    ¬ ∀ i : ℕ, i ≤ 8 → z+i•a ∈ edges S b := by
  intro all
  let r (i : ℕ) := z+i•a
  obtain ⟨i,d,lo,hi,last,p,q⟩ := nine_colors (fun j => r j ∈ S)
  have forbid (u : G) (m : r i+u ∈ S) (n : r (i+d)+u ∈ S)
      (k : r (i+d+d)+u ∈ S) : False := by
    have e := (ap _ m _ n _ k (by simp only [r,add_nsmul]; abel)).1
    have e' : r i = r i+d•a := by
      simpa only [r,add_nsmul,add_assoc] using add_right_cancel e
    exact long d lo hi (add_left_cancel (e'.symm.trans (add_zero _).symm))
  by_cases h : r i ∈ S
  · have m := p.mp h
    exact forbid 0 (by rwa [add_zero]) (by rwa [add_zero]) (by rw [add_zero]; exact q.mp m)
  have other (j : ℕ) (hj : j ≤ 8) (absent : r j ∉ S) : r j+b ∈ S := by
    by_contra n
    exact mem_edges.mp (all j hj) (iff_of_false absent n)
  have m : r (i+d) ∉ S := fun y => h (p.mpr y)
  exact forbid b (other _ (by omega) h) (other _ (by omega) m)
    (other _ last (fun y => m (q.mpr y)))

theorem long_count (ap : Free S) (sq : T = square t a b)
    (h : Four T t (t+a) (t+b) (t+a+b)) (b0 : b ≠ 0)
    (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0) :
    S.card ≤ 4 * (((sums S T).filter fun z => (columns S T z).card = 1).card +
                    ((sums S T).filter fun z => (columns S T z).card = 3).card) := by
  rw [← edge_count S sq h]
  exact (rows_le_edges ap b0).trans (four_per_change _ _ (no_nine ap long b))

end AbelianFour.Stability
