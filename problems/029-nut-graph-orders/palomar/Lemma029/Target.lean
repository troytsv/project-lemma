module

public import Lemma029.Reconstruct
public import Lemma029.Outside

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


namespace Target

abbrev W := V 17 (First 3) (Fin 4)
theorem H : Good (clique (Fin 4)) 3 := by
  have t := cliqueGood (Fin 4) (by simp)
  norm_num at t
  exact t
def G : SimpleGraph W := graph .meet 17 (firstGood 3) H

theorem physical :
    (∀ (i j : Fin 17) (a b : First 3), G.Adj (.inl (i,a)) (.inl (j,b)) ↔
      i≠j ∧ a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ ¬∃ x, x∈a.2.2.val ∧ x∈b.2.2.val) ∧
    (∀ (e f : Pair 17) (c d : Fin 4), G.Adj (.inr (e,c)) (.inr (f,d)) ↔
      (e≠f ∧ ∃ x, x∈e.val ∧ x∈f.val) ∧ c≠d) ∧
    (∀ (i : Fin 17) (a : First 3) (e : Pair 17) (c : Fin 4),
      G.Adj (.inl (i,a)) (.inr (e,c)) ↔ i∈e.val) :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem bal : balanced .meet (First 3) (Fin 4) 17 12 3 := by
  unfold balanced; rw [firstCard]; norm_num [Rule.val]

theorem diff : distinct .meet (First 3) (Fin 4) 17 12 3 := by
  unfold distinct; rw [firstCard]; norm_num [Rule.val]

theorem correct : Fintype.card W = 2839 ∧ Nut19.IsNut G ∧ Nut19.HasVertexOrbits G 2 ∧
    Nut19.HasEdgeOrbits G 3 ∧ ¬CommonGrid G := by
  refine ⟨?_,nut .meet (by decide) (firstGood 3) H bal,vertices .meet (by decide) (firstGood 3) H diff,
    edges .meet (by decide) (firstGood 3) H diff,?_⟩
  · rw [Fintype.card_sum,Fintype.card_prod,firstCard,Fintype.card_prod,cardPair,
        Fintype.card_fin,Fintype.card_fin]; decide
  intro h
  have z := grid_dvd .meet (by decide) (firstGood 3) H diff h
  rw [firstCard] at z
  exact (by decide : ¬ Nat.choose 17 2 ∣ 17*(45*3)) z

theorem degrees : (∀ i a, degree G (.inl (i,a)) = 256) ∧
    (∀ e c, degree G (.inr (e,c)) = 360) := by
  unfold G
  constructor
  · intro i a; rw [degPoint]; norm_num
  · intro e c; rw [degPair _ (by decide),firstCard]; norm_num [Rule.val]

theorem kernel (x : W → ℝ) : Nut19.InAdjKernel G x ↔
    ∃ c : ℝ, (∀ i a, x (.inl (i,a)) = -c) ∧ (∀ e b, x (.inr (e,b)) = 3*c) := by
  constructor
  · intro hx
    obtain ⟨t,h⟩ := uniqueProfile .meet (by decide) (firstGood 3) H x hx
    refine ⟨4*t,?_,?_⟩
    · intro i a; rw [h]; change t * (-(Fintype.card (Fin 4):ℝ)) = _; norm_num; ring
    · intro e b; rw [h]; change t * 12 = _; ring
  rintro ⟨c,u,v⟩ z
  have h : x = fun w => (c/4)*profile 17 (First 3) (Fin 4) 12 w := by
    funext w
    rcases w with ⟨i,a⟩|⟨e,b⟩
    · rw [u]; change -c = _ * (-(Fintype.card (Fin 4):ℝ)); norm_num
    · rw [v]; change 3*c = (c/4)*12; ring
  change row G.Adj x z = 0
  rw [h,factor]
  exact mul_eq_zero_of_right _ (profileZero .meet (by decide) (firstGood 3) H bal z)

end Target

end NutInc
