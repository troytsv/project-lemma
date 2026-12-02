import FourthOrder
import OddDerived

namespace Design16.FourthOrder
open Finset

theorem double_shell_arithmetic (E : Finset (Fin 16)) (t u s : Fin 16 → ℕ)
    (hE : E.card = 8) (ht : ∑ x ∈ E, t x = 4) (hu : ∑ x ∈ E, u x = 16)
    (degree : ∀ x ∈ E, s x + 4 = 8 * t x + 3 * u x)
    (budget : ∀ x ∈ E, s x + u x ≤ 9)
    (parity : ∀ x ∈ E, s x % 2 = 0) : False := by
  have cap (x : Fin 16) (hx : x ∈ E) : 2 * t x + u x ≤ 3 := by
    have a := degree x hx
    have b := budget x hx
    omega
  have total : (∑ x ∈ E, (2 * t x + u x)) = ∑ _x ∈ E, (3 : ℕ) := by
    rw [sum_add_distrib, ← mul_sum, ht, hu]
    simp [hE]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < E.card)
  have tight := (sum_eq_sum_iff_of_le cap).mp total x hx
  have a := degree x hx
  have b := parity x hx
  omega

def shellWeight (j : ℕ) : ℤ := (j.choose 2 : ℤ) - (j : ℤ) + 1

theorem point_quartet_moments (D : Finset Points) (A : Points) (x : Fin 16)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (hA : A.card = 4) (hx : x ∉ A) :
    (∑ B ∈ D.filter (x ∈ ·), (A ∩ B).card) = 56 ∧
      (∑ B ∈ D.filter (x ∈ ·), (A ∩ B).card.choose 2) = 30 := by
  let F := D.filter (x ∈ ·)
  have insertion (S : Points) : Design16.OddDerived.count F S = (D.filter (insert x S ⊆ ·)).card := by
    unfold Design16.OddDerived.count
    congr 1
    ext B
    simp only [F,mem_filter,insert_subset_iff]
    tauto
  have first : (∑ B ∈ F, (A ∩ B).card) = 56 := by
    calc
      _ = ∑ B ∈ F, (A ∩ B).card.choose 1 :=
        sum_congr rfl (fun _ _ => (Nat.choose_one_right _).symm)
      _ = ∑ S ∈ A.powersetCard 1, Design16.OddDerived.count F S :=
        (Design16.OddDerived.moments F A 1).symm
      _ = ∑ _S ∈ A.powersetCard 1, 14 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨ss,h1⟩ := mem_powersetCard.mp hS
        have he : x ∉ S := fun h => hx (ss h)
        have hc : (insert x S).card = 2 := by rw [card_insert_of_notMem he,h1]
        rw [insertion]
        simpa [hc,multiplicity] using lower D id sz bal (insert x S) (by rw [hc]; decide)
      _ = _ := by norm_num [card_powersetCard,hA]
  have second : (∑ B ∈ F, (A ∩ B).card.choose 2) = 30 := by
    rw [← Design16.OddDerived.moments]
    calc
      _ = ∑ _S ∈ A.powersetCard 2, 5 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨ss,h2⟩ := mem_powersetCard.mp hS
        have he : x ∉ S := fun h => hx (ss h)
        rw [insertion]
        exact bal _ (by rw [card_insert_of_notMem he,h2])
      _ = _ := by norm_num [card_powersetCard,hA]; decide
  exact ⟨first,second⟩

theorem double_shell_weight (D : Finset Points) (A : Points) (x : Fin 16)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (hA : A.card = 4) (hx : x ∉ A) :
    (∑ B ∈ D.filter (x ∈ ·), shellWeight (A ∩ B).card) = 9 := by
  let F := D.filter (x ∈ ·)
  have hF : F.card = 35 := by
    simpa [F,multiplicity] using lower D id sz bal ({x} : Points) (by simp)
  obtain ⟨first,second⟩ := point_quartet_moments D A x sz bal hA hx
  have m1 : (∑ B ∈ F, ((A ∩ B).card : ℤ)) = 56 := by exact_mod_cast first
  have m2 : (∑ B ∈ F, ((A ∩ B).card.choose 2 : ℤ)) = 30 := by exact_mod_cast second
  change (∑ B ∈ F, shellWeight (A ∩ B).card) = 9
  simp [shellWeight,sum_add_distrib,sum_sub_distrib,m1,m2,hF]

theorem double_shell_budget (D S T : Finset Points) (A : Points) (x : Fin 16)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (D.filter (U ⊆ ·)).card = 5)
    (hA : A.card = 4) (hx : x ∉ A)
    (hs : S ⊆ D.filter (x ∈ ·)) (ht : T ⊆ D.filter (x ∈ ·))
    (h3 : ∀ B ∈ S, (A ∩ B).card = 3) (h0 : ∀ B ∈ T, (A ∩ B).card = 0)
    (disj : Disjoint S T) : S.card + T.card ≤ 9 := by
  have nonneg (B : Points) : 0 ≤ shellWeight (A ∩ B).card := by
    have upper := (card_le_card inter_subset_left (s := A ∩ B) (t := A)).trans_eq hA
    interval_cases n : (A ∩ B).card <;> decide
  have cap := sum_le_sum_of_subset_of_nonneg (f := fun B => shellWeight (A ∩ B).card)
    (union_subset hs ht) (fun B _ _ => nonneg B)
  have s : (∑ B ∈ S, shellWeight (A ∩ B).card) = (S.card : ℤ) := by
    calc
      _ = ∑ _B ∈ S, (1 : ℤ) := sum_congr rfl (fun B hb => by rw [h3 B hb]; decide)
      _ = _ := by simp
  have t : (∑ B ∈ T, shellWeight (A ∩ B).card) = (T.card : ℤ) := by
    calc
      _ = ∑ _B ∈ T, (1 : ℤ) := sum_congr rfl (fun B hb => by rw [h0 B hb]; decide)
      _ = _ := by simp
  rw [sum_union disj,s,t,double_shell_weight D A x sz bal hA hx] at cap
  exact_mod_cast cap

end Design16.FourthOrder

#print axioms Design16.FourthOrder.double_shell_arithmetic
#print axioms Design16.FourthOrder.point_quartet_moments
#print axioms Design16.FourthOrder.double_shell_weight
#print axioms Design16.FourthOrder.double_shell_budget
