module

public import Lemma040.C16Group
public import Lemma040.C16Seven

@[expose] public section

namespace Capacity16.Points
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {B : Board v}

/-- A predicate on types counts point IDs when summed with multiplicities. -/
theorem filtered (B : Board v) (P : Finset Nat → Prop) [DecidablePred P] :
    (∑ S ∈ (family B).filter P, copies B S) =
      (univ.filter (fun x : Fin v => P (labels B x))).card := by
  have e := regroup B (fun S => if P S then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at e
  rw [sum_filter,e,← sum_filter,← card_eq_sum_ones]

/-- The charge on original point IDs equals the price of the original blocks
    at their own sizes. Blocks need not be full or pairwise different. -/
theorem charges (c : Cover k B) (two : 2 ≤ v) (p : Nat → Nat) :
    (∑ x : Fin v, ∑ i ∈ labels B x, p i) =
      ∑ j : Fin 16, p j.val * (B j).card := by
  calc
    _ = ∑ S ∈ family B, (∑ i ∈ S, p i) * copies B S := by
      rw [← regroup B (fun S => ∑ i ∈ S, p i)]
      exact sum_congr rfl fun _ _ => Nat.mul_comm _ _
    _ = ∑ i ∈ range 16, p i * Weighted.load (family B) (copies B) i :=
      (group c two).price_eq p
    _ = _ := by
      symm
      refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.isLt)
        (fun _ _ _ _ e => Fin.ext e) ?_ ?_
      · exact fun i hi => ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
      · intro j _
        rw [Weighted.load,sum_filter,load B j]

/-- Direct consequences on the point IDs, before any support reduction. -/
theorem entrance (k3 : 3 ≤ k) (large : 41*k ≤ 12*v) (c : Cover k B) :
    Weighted k v (family B) (copies B) ∧
    (∀ x : Fin v, 4 ≤ (labels B x).card) ∧
    5*v ≤ 16*k + (univ.filter (fun x : Fin v => (labels B x).card = 4)).card ∧
    (∀ F ∈ family B, F.card = 4 →
      (univ.filter (fun x : Fin v => F ⊆ labels B x)).card ≤ (4*k - v)/3) := by
  have h := weighted k3 large c
  refine ⟨h,fun x => h.min_four k3 large (mem_image_of_mem _ (mem_univ x)),?_,?_⟩
  · rw [← filtered B (fun S => S.card = 4)]
    exact h.lower k3 large
  · intro F f sz
    rw [← filtered B (fun S => F ⊆ S)]
    exact h.supersets_le f sz

/-- Count distinct types of four labels, not the number of points of
    these types. This is an implication for a supplied covering. -/
theorem enough (c : Cover k B)
    (rangeOrPair :
      (3 ≤ k ∧ 24*k ≤ 7*v ∧ ¬ (7*v = 24*k ∧ 21 ∣ k)) ∨
      k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) :
    7 ≤ ((family B).filter fun F => F.card = 4).card := by
  rcases rangeOrPair with ⟨k3,geo,ex⟩ | pair
  · exact (weighted k3 (by omega) c).geometry k3 geo ex
  · obtain ⟨k3,large,_⟩ := Weighted.literal_test k v pair
    exact (weighted k3 large c).literal pair

end Capacity16.Points
