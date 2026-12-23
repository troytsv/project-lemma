module

public import Lemma029.Overlap

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


namespace Triple

abbrev T := Piece 7 3
def J (p q : T) := overlapSize p q = 1
def tot (p q : T) : ℕ :=
  ∑ u : T, if overlapSize p u = 1 ∧ overlapSize q u = 1 then 1 else 0

theorem iso (p q x y : T) (e : overlapSize p q = overlapSize x y) :
    tot p q = tot x y := by
  obtain ⟨σ,rfl,rfl⟩ := liftCommon p q x y e
  unfold tot
  apply Fintype.sum_equiv (piecePerm σ)
  intro u
  simp only [overlapSize_perm]

def start : T := ⟨{0,1,2},by decide⟩
def rep : Fin 4 → T
| 0 => ⟨{3,4,5},by decide⟩
| 1 => ⟨{2,3,4},by decide⟩
| 2 => ⟨{1,2,3},by decide⟩
| 3 => start

set_option maxHeartbeats 850000 in
theorem four : ∀ i : Fin 4, overlapSize start (rep i) = i.val ∧
    tot start (rep i) = (if i.val=3 then 18 else 9) := by
  decide +kernel

theorem count (p q : T) : tot p q = (if p=q then 18 else 9) := by
  have bound : overlapSize p q ≤ 3 := (card_le_card inter_subset_left).trans_eq p.property
  let i : Fin 4 := ⟨overlapSize p q,by omega⟩
  have e : overlapSize p q = 3 ↔ p=q := by
    constructor
    · intro eq
      have u : p.val ∩ q.val = p.val := eq_of_subset_of_card_le inter_subset_left
        (by rw [p.property]; exact eq.ge)
      have v : p.val ∩ q.val = q.val := eq_of_subset_of_card_le inter_subset_right
        (by rw [q.property]; exact eq.ge)
      exact Subtype.ext (u.symm.trans v)
    · rintro rfl; simp [overlapSize,p.property]
  rw [iso p q start (rep i) (four i).1.symm,(four i).2]
  simp only [i,e]

theorem symm {p q : T} (h : J p q) : J q p := by
  simpa only [J,overlapSize,inter_comm q.val p.val] using h

theorem reg : regular J 18 := by
  intro p
  have sz := count p p
  have e : row J (fun _ => 1) p = ↑(tot p p) := by
    simp only [row,tot,Nat.cast_sum]
    apply sum_congr rfl
    intro q _
    by_cases h : overlapSize p q = 1 <;> simp [J,h]
  simp [e,sz]

theorem square (f : T → ℝ) (p : T) : row J (row J f) p = 9*(∑ q, f q)+9*f p := by
  have e : row J (row J f) p = ∑ q, ↑(tot p q)*f q := by
    unfold row
    simp_rw [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [tot,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro m _
    have h : J m q ↔ J q m := ⟨symm,symm⟩
    by_cases u : J p m <;> by_cases v : J q m <;> simp [h,u,v,← show J p m = (overlapSize p m = 1) from rfl,
      ← show J q m = (overlapSize q m = 1) from rfl]
  rw [e,mul_sum]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq p (fun q => 9*f q)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [count]; by_cases h : p=q <;> simp [h]; ring

theorem good : Good J 18 := by
  refine ⟨fun _ _ => symm,by norm_num,overlapSizeArcs 1,reg,?_⟩
  apply faithfulOfConst reg (by norm_num)
  intro f e p q
  have h (u : T) := square f u
  simp only [show row J f = fun _ => 0 from funext e, constRow reg 0] at h
  linarith [h p,h q]

end Triple

end NutInc
