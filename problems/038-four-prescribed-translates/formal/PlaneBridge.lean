import PlaneLiteral
import StablePlane

/-! Compare the independently supplied formulation to the signed interface
at arbitrary universe. Neither direction of the comparison uses the bound. -/
namespace AbelianFour.Stability.Checks
open AbelianTriple Finset

universe u

def direct : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {S T : Finset G},
    Free S → Free T → T.card = 4 → Rectangle T →
    (¬ ∃ t a b, T = square t a b ∧ Plane a b) →
    ((sums S T).filter fun z => (columns S T z).card = 1).card +
    ((sums S T).filter fun z => (columns S T z).card = 3).card ≤
      6 * ((sums S T).card - 2 * S.card) →
    S.card ≤ 24 * ((sums S T).card - 2 * S.card)

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}

lemma rect_iff (n : T.card = 4) :
    Rectangle T ↔ ∃ t a b : G, T = {t,t+a,t+b,t+a+b} := by
  constructor
  · rintro ⟨t,a,b,sq,_⟩
    exact ⟨t,a,b,sq⟩
  rintro ⟨t,a,b,sq⟩
  refine ⟨t,a,b,sq,?_⟩
  let A : Finset G := {t+a,t+b,t+a+b}
  have ne : t ∉ A := by
    intro h
    rw [sq,card_insert_of_mem h] at n
    have small : A.card ≤ 3 := card_le_three
    exact absurd (n ▸ small : 4 ≤ 3) (by decide)
  have nc : A.card + 1 = 4 := (card_insert_of_notMem ne).symm.trans (sq ▸ n)
  have nc' : A.card = 3 := by omega
  obtain ⟨bc,bd,cd⟩ := card_triple_eq_three_iff.mp nc'
  simp only [A,mem_insert,mem_singleton, not_or] at ne
  refine ⟨?_,?_,?_,?_,ne.1,ne.2.1,ne.2.2,bc,bd,cd,?_⟩
  · simp [sq]
  · simp [sq]
  · simp [sq]
  · simp [sq]
  · intro u hu
    simpa only [sq,mem_insert,mem_singleton] using hu

lemma off_iff (T : Finset G) :
    (¬ ∃ t a b, T = square t a b ∧ Plane a b) ↔
    (¬ ∃ t a b, T = {t,t+a,t+b,t+a+b} ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) := by
  apply not_congr
  constructor
  · rintro ⟨t,a,b,h,p⟩
    exact ⟨t,a,b,h,p.a0,p.b0,p.ab,p.anb,p.a3,p.b3⟩
  · rintro ⟨t,a,b,h,a0,b0,ab,anb,a3,b3⟩
    exact ⟨t,a,b,h,a0,b0,ab,anb,a3,b3⟩

theorem raw_iff : direct.{u} ↔ raw.{u} := by
  constructor
  · intro bound G add dec S T ap ft n rect off odd
    apply bound ap ft n ((rect_iff n).mpr rect) ((off_iff T).mpr off)
    simp_rw [col_card]
    exact odd
  · intro bound G add dec S T ap ft n rect off odd
    simp_rw [col_card] at odd
    exact bound G S T ap ft n ((rect_iff n).mp rect) ((off_iff T).mp off) odd

theorem actual : raw.{u} :=
  raw_iff.mp (@AbelianFour.Stability.rectangle_gap.{u})

theorem checked : raw.{0} := actual

end AbelianFour.Stability.Checks
