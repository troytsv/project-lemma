import OddShellPhysical

namespace Design16.FourthOrder
open Finset

private theorem incidences (F : Finset Points) (V : Points) :
    (∑ x ∈ V, (F.filter (x ∈ ·)).card) = ∑ B ∈ F, (V ∩ B).card := by
  calc
    _ = ∑ x ∈ V, ∑ B ∈ F, (if x ∈ B then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      rfl
    _ = ∑ B ∈ F, ∑ x ∈ V, (if x ∈ B then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro B _
      have eq : V.filter (· ∈ B) = V ∩ B := by ext x; simp
      rw [sum_boole,eq]
      rfl

theorem forbidden_quartet_shell (F : Finset Points) (Q D : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (hd : D.card = 4) (sep : Disjoint Q D)
    (anchors : (F.filter (Q ⊆ ·)).card = 4)
    (doubles : ∀ x ∈ D, ((F.filter (Q ⊆ ·)).filter (x ∈ ·)).card = 2)
    (singles : ∀ B ∈ F, (Q ∩ B).card = 1 → (D ∩ B).card = 3)
    (threes : ∀ B ∈ F, (Q ∩ B).card = 3 → (D ∩ B).card = 0) : False := by
  classical
  let A := F.filter (Q ⊆ ·)
  let G := F.filter (fun B => (Q ∩ B).card = 3)
  let E : Points := univ \ (Q ∪ D)
  let t (x : Fin 16) := (A.filter (x ∈ ·)).card
  let u (x : Fin 16) := (G.filter (x ∈ ·)).card
  have hE : E.card = 8 := by
    change ((univ : Points) \ (Q ∪ D)).card = 8
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_union_of_disjoint sep,hq,hd]
  have full (B : Points) : (Q ∩ B).card = 4 ↔ Q ⊆ B := by
    constructor
    · intro h
      have eq : Q ∩ B = Q := eq_of_subset_of_card_le inter_subset_left (by rw [h,hq])
      rw [← eq]
      exact inter_subset_right
    · intro h
      rw [inter_eq_left.mpr h,hq]
  have hG : G.card = 4 := by
    have moment : (∑ B ∈ F, (Q ∩ B).card.choose 3) = 20 := by
      rw [← Design16.OddDerived.moments]
      calc
        _ = ∑ _S ∈ Q.powersetCard 3, 5 := by
          apply sum_congr rfl
          intro S hS
          exact bal S (mem_powersetCard.mp hS).2
        _ = _ := by norm_num [hq,card_powersetCard]
    have expansion : (∑ B ∈ F, (Q ∩ B).card.choose 3) = G.card + 4 * A.card := by
      calc
        _ = ∑ B ∈ F, ((if (Q ∩ B).card = 3 then 1 else 0 : ℕ) + (if Q ⊆ B then 4 else 0)) := by
          apply sum_congr rfl
          intro B _
          simp only [← full B]
          have up := (card_le_card (inter_subset_left (s₁ := Q) (s₂ := B))).trans_eq hq
          interval_cases n : (Q ∩ B).card <;> decide
        _ = _ := by simp [sum_add_distrib,A,G,sum_ite,Nat.mul_comm]
    change A.card = 4 at anchors
    omega
  have pieces (B : Points) : (E ∩ B).card + (Q ∩ B).card + (D ∩ B).card = B.card := by
    have hdj : Disjoint (Q ∩ B) (D ∩ B) := sep.mono inter_subset_left inter_subset_left
    have e₁ : B.filter (· ∈ Q ∪ D) = (Q ∩ B) ∪ (D ∩ B) := by
      ext x; simp only [mem_filter,mem_union,mem_inter]; tauto
    have e₂ : B.filter (· ∉ Q ∪ D) = E ∩ B := by
      ext x; simp [E,and_comm]
    have sum := card_filter_add_card_filter_not (s := B) (fun x => x ∈ Q ∪ D)
    rw [e₁,e₂,card_union_of_disjoint hdj] at sum
    omega
  have d_total : (∑ B ∈ A, (D ∩ B).card) = 8 := by
    rw [← incidences]
    calc
      _ = ∑ _x ∈ D, 2 := sum_congr rfl doubles
      _ = _ := by simp [hd]
  have t_total : (∑ x ∈ E, t x) = 4 := by
    change (∑ x ∈ E, (A.filter (x ∈ ·)).card) = 4
    rw [incidences]
    have total : (∑ B ∈ A, (E ∩ B).card) + (∑ B ∈ A, (D ∩ B).card) = 12 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _B ∈ A, 3 := by
          apply sum_congr rfl
          intro B hB
          obtain ⟨hF,hQB⟩ := mem_filter.mp hB
          have eq := pieces B
          rw [inter_eq_left.mpr hQB,hq,sz B hF] at eq
          omega
        _ = _ := by simp [A,anchors]
    omega
  have u_total : (∑ x ∈ E, u x) = 16 := by
    change (∑ x ∈ E, (G.filter (x ∈ ·)).card) = 16
    rw [incidences]
    calc
      _ = ∑ _B ∈ G, 4 := by
        apply sum_congr rfl
        intro B hB
        obtain ⟨hF,h3⟩ := mem_filter.mp hB
        have eq := pieces B
        rw [h3,threes B hF h3,sz B hF] at eq
        omega
      _ = _ := by simp [hG]
  have cap : (∑ x ∈ E, (2 * t x + u x)) ≤ ∑ _x ∈ E, (2 : ℕ) := by
    apply sum_le_sum
    intro x hx
    have hx' := (mem_sdiff.mp hx).2
    have hxq : x ∉ Q := fun h => hx' (mem_union_left _ h)
    have hxd : x ∉ D := fun h => hx' (mem_union_right _ h)
    have bound := odd_shell_point_cap F Q D x sz bal hq hd sep hxq hxd singles threes
    change 2 * ((F.filter (x ∈ ·)).filter (fun B => (Q ∩ B).card = 4)).card +
      ((F.filter (x ∈ ·)).filter (fun B => (Q ∩ B).card = 3)).card ≤ 2 at bound
    have four : (F.filter (x ∈ ·)).filter (fun B => (Q ∩ B).card = 4) = A.filter (x ∈ ·) := by
      ext B; simp only [A,mem_filter,full]; tauto
    have three : (F.filter (x ∈ ·)).filter (fun B => (Q ∩ B).card = 3) = G.filter (x ∈ ·) := by
      ext B; simp only [G,mem_filter]; tauto
    rw [four,three] at bound
    exact bound
  rw [sum_add_distrib,← mul_sum,t_total,u_total] at cap
  simp [hE] at cap

end Design16.FourthOrder

#print axioms Design16.FourthOrder.forbidden_quartet_shell
