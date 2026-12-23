module

public import Lemma029.Orbits

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

open Nut19

/-- Point--pair construction. Adjacency, real kernel and full orbits use the
    original Problem 006 definitions. The two label relations may contain loops. -/
theorem construction (rule : Rule) [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (bal : balanced rule A B n r s) (ne : distinct rule A B n r s) :
    ExistsNutOfOrder (n*Fintype.card A + n.choose 2 * Fintype.card B) := by
  refine ⟨V n A B,inferInstance,?_,graph rule n F H,nut rule hn F H bal,vertices rule hn F H ne,edges rule hn F H ne⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,cardPair]

abbrev First (c : ℕ) := Fin c × Fin 3 × Pair 6
def labels (c : ℕ) : Rel (First c) := times Eq (times (clique (Fin 3)) apart)

theorem firstCard (c : ℕ) : Fintype.card (First c) = 45*c := by
  rw [Fintype.card_prod,Fintype.card_prod,cardPair,Fintype.card_fin,Fintype.card_fin]
  rw [show Nat.choose 6 2 = 15 by decide]; ring

theorem firstGood (c : ℕ) : Good (labels c) 12 := by
  have h := (diagGood (Fin c)).timesGood
    ((cliqueGood (Fin 3) (by simp)).timesGood apartGood)
  norm_num at h
  exact h

instance pairSix : Nonempty (Pair 6) := ⟨edge 0 1 (by decide)⟩

/-- An unbounded sequence of pair-label sizes of fixed density 3/4. -/
def pack (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => pack d h * (d+h+1)

abbrev realizes (t : ℕ) (s : ℝ) : Prop :=
  ∃ (B : Type) (u : Fintype B), Nonempty B ∧ @Fintype.card B u = t ∧
    ∃ S : Rel B, @Good B u S s

theorem packReal (d : ℕ) (hd : 1≤d) (h : ℕ) :
    ∃ s, realizes (pack d h) s ∧ (pack d h:ℝ)*d = s*((d:ℝ)+h) := by
  induction h with
  | zero =>
    refine ⟨1,⟨Fin 1,inferInstance,inferInstance,by simp [pack],Eq,diagGood (Fin 1)⟩,?_⟩
    simp [pack]
  | succ h ih =>
    obtain ⟨s,⟨D,u,w,c,T,H⟩,eq⟩ := ih
    let k := d+h+1
    have pos : 2≤Fintype.card (Fin k) := by simp [k]; omega
    refine ⟨s*(Fintype.card (Fin k)-1:ℝ),⟨D × Fin k,inferInstance,inferInstance,?_,
      times T (clique (Fin k)),H.timesGood (cliqueGood _ pos)⟩,?_⟩
    · rw [pack,Fintype.card_prod,c,Fintype.card_fin]
    · rw [pack,Fintype.card_fin]
      unfold k
      push_cast
      linear_combination ((d:ℝ)+h+1) * eq

theorem point17 [Nonempty B] (H : Good S s) (ratio : 3*(Fintype.card B:ℝ) = 4*s) :
    ExistsNutOfOrder (17 * (135 + 8*Fintype.card B)) := by
  have e : 17 * (135 + 8*Fintype.card B) =
      17*Fintype.card (First 3) + (17:ℕ).choose 2 * Fintype.card B := by
    rw [firstCard,show Nat.choose 17 2 = 136 by decide]; ring
  rw [e]
  apply construction .meet (by decide) (firstGood 3) H
  · unfold balanced; rw [firstCard]; simp only [Rule.val]; push_cast; linarith
  · unfold distinct; rw [firstCard]; simp only [Rule.val]; push_cast; linarith [H.pos]

theorem family17 (h : ℕ) (hh : 1≤h) : ExistsNutOfOrder (17*(135 + 8*pack (3*h) h)) := by
  obtain ⟨s,⟨D,u,w,c,T,H⟩,eq⟩ := packReal (3*h) (by omega) h
  rw [← c]
  apply point17 H
  rw [c]
  push_cast at eq
  apply mul_right_cancel₀ (show (h:ℝ)≠0 by positivity)
  linear_combination eq

theorem order2839 : ExistsNutOfOrder 2839 := family17 1 (by decide)

theorem packBound (d h : ℕ) (hd : 1≤d) : h+1 ≤ pack d h := by
  induction h with
  | zero => simp [pack]
  | succ h ih =>
    rw [pack]
    nlinarith

theorem unbounded17 (m : ℕ) : ∃ k : ℕ, m < k ∧ Odd k ∧ ExistsNutOfOrder (17*k) := by
  let h := m+1
  refine ⟨135+8*pack (3*h) h,?_,⟨67+4*pack (3*h) h,by omega⟩,family17 h (by omega)⟩
  have := packBound (3*h) h (by omega)
  omega

end NutInc
