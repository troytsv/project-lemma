module

public import Lemma040.PSPacked
public import Lemma040.PSReserve

@[expose] public section

namespace Capacity16.Pencil7.Pay
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k v r : Nat} {B : Family} {u : Mask → Nat}
    {p : Price} {hit ban : List Nat}

/-- A strict superset also owes the surcharge. Every incident retained
    pencil contributes, even if there are several. -/
theorem contains_paid {X : Mask} {j : Nat} (hj : j ∈ range 7) (sub : pencil j ⊆ X)
    (paid : p.d ≤ (pencil j).sum p.G + p.H j) : p.d ≤ p.bill X := by
  apply paid.trans
  apply Nat.add_le_add (sum_le_sum_of_subset sub)
  have h := single_le_sum (f := fun i => if pencil i ⊆ X then p.H i else 0)
    (fun _ _ => Nat.zero_le _) hj
  rwa [ite_eq_left sub] at h

theorem minimum (n : Normal k v r B u) (rule : Applies B hit ban)
    (proof : accept p hit ban = true) (X : Mask) (s : X ∈ B) : p.d ≤ p.bill X := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at proof
  obtain ⟨⟨⟨⟨⟨len,_⟩,sm⟩,lim⟩,fixed⟩,ok⟩ := proof
  by_cases isCone : ∃ j ∈ range 7, pencil j ⊆ X
  · obtain ⟨j,hj,inc⟩ := isCone
    apply contains_paid hj inc
    have bill := fixed j (List.mem_range.mpr (mem_range.mp hj))
    rw [cost_sum _ len] at bill
    exact bill
  · have never : ∀ j ∈ range 7, ¬ pencil j ⊆ X :=
      fun j hj sub => isCone ⟨j,hj,sub⟩
    have large : 5 ≤ X.card := by
      have h := n.size X s
      by_contra small
      have t : X ∈ Weighted.fours B := mem_filter.mpr ⟨s,by omega⟩
      rw [n.grid,← index_rows] at t
      obtain ⟨j,hj,hx⟩ := mem_image.mp t
      exact never j hj (le_of_eq hx)
    have hits : ∀ m ∈ masks ++ hit, (X ∩ cells m).Nonempty := by
      intro m hm
      rcases List.mem_append.mp hm with a|b
      · obtain ⟨j,hj,rfl⟩ := from_list a
        exact n.wt.meet X s _ (present n hj).1
      · exact rule.meets X s m b
    have not_banned : ∀ m ∈ ban, cells m ≠ X := fun m hm eq =>
      rule.absent m hm (eq.symm ▸ s)
    exact (packed_sound p hit ban len sm lim ok (n.wt.sub X s)
      large hits never not_banned).trans (Nat.le_add_right _ _)

/-- Sum charges by label and by retained pencil. No shrinking of the
    family and no bound on a single weight in place of a superset sum. -/
theorem spend (n : Normal k v r B u) (p : Price) :
    (∑ X ∈ B, p.bill X * u X) ≤ p.S*k + p.T*((4*k-v)/3) := by
  simp only [Price.bill, Nat.add_mul, sum_add_distrib]
  apply Nat.add_le_add (n.wt.price_le p.G)
  simp only [sum_mul]
  rw [sum_comm]
  unfold Price.T
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have f := present n hj
  have bound := Nat.mul_le_mul_left (p.H j) (n.wt.supersets_le f.1 f.2)
  rw [Weighted.supersetWeight,sum_filter,mul_sum] at bound
  simpa only [ite_mul,mul_ite,zero_mul,mul_zero] using bound

/-- Arbitrary reservation after clearing a common denominator. Choose L=M=1
    for one original unit per member of J or L=24, M=k for weight 24*u/k. -/
theorem reserved (n : Normal k v r B u) (rule : Applies B hit ban)
    (proof : accept p hit ban = true) {J : Family} {L M : Nat}
    (sub : J ⊆ B) (unit : ∀ X ∈ J, M ≤ L*u X) :
    L*(p.d*v) + M*(J.sum p.bill) ≤
      L*(p.S*k + p.T*((4*k-v)/3)) + M*(J.card*p.d) := by
  have h := reserve sub unit (minimum n rule proof)
  rw [n.wt.total] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left L (spend n p)) le_rfl)

/-- Ordinary bound. No reservations are needed in the common-price proof. -/
theorem ordinary (n : Normal k v r B u) (rule : Applies B hit ban)
    (proof : accept p hit ban = true) :
    p.d*v ≤ p.S*k + p.T*((4*k-v)/3) := by
  have h := reserved n rule proof (J := ∅) (L := 1) (M := 0)
    (empty_subset _) (fun _ _ => Nat.zero_le _)
  simpa using h

/-- Reserve one unit for every required member without scaling. -/
theorem one_each (n : Normal k v r B u) (rule : Applies B hit ban)
    (proof : accept p hit ban = true) {J : Family} (sub : J ⊆ B) :
    p.d*v + J.sum p.bill ≤ p.S*k + p.T*((4*k-v)/3) + J.card*p.d := by
  have h := reserved n rule proof sub (L := 1) (M := 1)
    (fun X hx => by rw [Nat.one_mul]; exact Nat.succ_le_of_lt (n.wt.pos X (sub hx)))
  simpa using h

/-- One leaf at either smaller target. J can include the seven required fours
    and all designated tests. A branch decision still has to supply J and the
    hit and absence facts. -/
theorem at_small (n : Normal k v r B u) (rule : Applies B hit ban)
    (proof : accept p hit ban = true) {J : Family} (sub : J ⊆ B)
    (targets : (v = 65 ∧ k = 19) ∨ (v = 82 ∧ k = 24)) :
    82*p.d + J.sum p.bill ≤ 24*p.S + 4*p.T + J.card*p.d := by
  have step : ∀ X ∈ J, k ≤ 24*u X := by
    intro X hx
    have := n.wt.pos X (sub hx)
    omega
  exact smaller (by omega) (by omega) (by omega) (reserved n rule proof sub step)

end Capacity16.Pencil7.Pay
