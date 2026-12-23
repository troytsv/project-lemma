module

public import Lemma029.Grid
public import Lemma029.Table

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

open Nut19

def Outside (m : ℕ) : Prop :=
  ∃ (W : Type) (fin : Fintype W), @Fintype.card W fin = m ∧
    ∃ G : SimpleGraph W, @IsNut W fin G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ ¬CommonGrid G

theorem outside (rule : Rule) [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (bal : balanced rule A B n r s)
    (ne : distinct rule A B n r s) (nd : ¬ n.choose 2 ∣ n * Fintype.card A) :
    Outside (n*Fintype.card A + n.choose 2 * Fintype.card B) := by
  refine ⟨V n A B,inferInstance,?_,graph rule n F H,nut rule hn F H bal,vertices rule hn F H ne,
    edges rule hn F H ne,fun g => nd (grid_dvd rule hn F H ne g)⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,cardPair]

def Example.diff (x : Example) : Bool := decide (¬x.n.choose 2 ∣ x.n*x.a.size)

theorem Example.outside (x : Example) (ok : x.test = true) (ds : x.diff = true) : Outside x.order := by
  obtain ⟨A,u,wa,e,R,g⟩ := x.a.ok
  obtain ⟨B,v,wb,h,S,l⟩ := x.b.ok
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨hn,b,d⟩ := ok
  unfold order
  rw [← e,← h]
  apply NutInc.outside x.rule hn g l
  · rw [balanced,e,h,← exactVal x.rule x.n hn]; exact_mod_cast b
  · rw [distinct,e,h,← exactVal x.rule x.n hn,← Nat.cast_one (R:=ℝ),
      ← Nat.cast_sub (by omega : 1≤x.n)]
    exact_mod_cast d
  · rw [e]; exact of_decide_eq_true ds

set_option maxHeartbeats 1500000 in
theorem examplesDiff : examples.all Example.diff = true := by decide +kernel

theorem tableOutside : ∀ n ∈ orders, Outside n := by
  intro n h
  rw [← checked.2] at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact x.outside (List.all_eq_true.mp checked.1 x hx) (List.all_eq_true.mp examplesDiff x hx)

theorem point17Outside [Nonempty B] (H : Good S s) (ratio : 3*(Fintype.card B:ℝ) = 4*s) :
    Outside (17 * (135 + 8*Fintype.card B)) := by
  have e : 17 * (135 + 8*Fintype.card B) =
      17*Fintype.card (First 3) + (17:ℕ).choose 2 * Fintype.card B := by
    rw [firstCard,show Nat.choose 17 2 = 136 by decide]; ring
  rw [e]
  apply outside .meet (by decide) (firstGood 3) H
  · unfold balanced; rw [firstCard]; simp only [Rule.val]; push_cast; linarith
  · unfold distinct; rw [firstCard]; simp only [Rule.val]; push_cast; linarith [H.pos]
  · rw [firstCard]; decide

theorem familyOutside (h : ℕ) (hh : 1≤h) : Outside (17*(135 + 8*pack (3*h) h)) := by
  obtain ⟨s,⟨D,u,w,c,T,H⟩,eq⟩ := packReal (3*h) (by omega) h
  rw [← c]
  apply point17Outside H
  rw [c]
  push_cast at eq
  apply mul_right_cancel₀ (show (h:ℝ)≠0 by positivity)
  linear_combination eq

end NutInc
