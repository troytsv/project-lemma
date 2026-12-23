module

public import Lemma031.Weights78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem dn : 0 ≤ z.delta := z.delta_nonneg

theorem ef (a b : Edge) : extra a b = extra b a := by
  by_cases h : a = b
  · rw [h]
  simp only [extra,h,Ne.symm h,ite_false,inter_comm]

theorem cross {a b : Edge} (ha : a ∈ z.F) (hb : b ∈ z.F)
    (ne : a ≠ b) (zero : extra a b = 0) : (a ∩ b).card = 1 := by
  have e := card_pos.mpr (z.hi a (z.in_s ha) b (z.in_s hb))
  rw [extra,ite_eq_right ne] at zero
  omega

theorem extra_nn (p q : Edge) (hq : q ∈ z.s) : 0 ≤ (extra p q : ℝ)*z.w q :=
  mul_nonneg (Nat.cast_nonneg _) (z.hw q hq)

theorem pay_one (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.s) :
    (extra p q:ℝ)*z.w q ≤ 3*(17-z.w p) :=
  le_trans (single_le_sum (f := fun b => (extra p b:ℝ)*z.w b) (z.extra_nn p) hq)
    (z.charge p hp)

theorem conflict (p q : Edge) (hp : p ∈ z.F) (hq : q ∈ z.F) (e : 1 ≤ extra p q) :
    17/2 ≤ (17-z.w p) + (17-z.w q) := by
  have one (a b : Edge) (ha : a ∈ z.F) (hb : b ∈ z.F) (h : 1 ≤ extra a b) :
      z.w b ≤ 3*(17-z.w a) :=
    le_trans (le_mul_of_one_le_left (z.hw b (z.in_s hb)) (by exact_mod_cast h))
      (z.pay_one a ha b (z.in_s hb))
  linarith [one p q hp hq e,one q p hq hp (by rw [ef];exact e)]

theorem d_mono {A B : Family} (a : A ⊆ B) (b : B ⊆ z.F) : z.D A ≤ z.D B :=
  sum_le_sum_of_subset_of_nonneg a (fun p hp _ => z.deficit p (b hp))

theorem d_nn {A : Family} (a : A ⊆ z.F) : 0 ≤ z.D A :=
  sum_nonneg fun p hp => z.deficit p (a hp)

theorem d_floor {A : Family} (a : A ⊆ z.F) {p q : Edge}
    (hp : p ∈ A) (hq : q ∈ A) (e : 1 ≤ extra p q) : 17/2 ≤ z.D A := by
  have ne : p ≠ q := by rintro rfl; simp [extra] at e
  have h := z.d_mono (show ({p,q} : Family) ⊆ A by simp [insert_subset_iff,hp,hq]) a
  rw [D,sum_pair ne] at h
  exact le_trans (z.conflict p q (a hp) (a hq) e) h

def Misses (A : Family) (m : ℕ) : Prop :=
  ∀ B : Family, B ⊆ A → Linear78 B → B.card + m ≤ A.card

theorem no_nine {A : Family} (a : A ⊆ z.F) (l : Linear78 A) : A.card ≤ 8 := by
  by_contra! bad
  obtain ⟨B,b,c⟩ := exists_subset_card_eq (show 9 ≤ A.card by omega)
  exact (z.valid B (b.trans (a.trans (filter_subset _ _))) (fun _ h => z.size_F (a (b h)))
    (fun p hp q hq => l p (b hp) q (b hq))).1 c

theorem extend {A : Family} {p : Edge} (hp : p ∈ z.F) (a : A ⊆ z.F)
    (l : Linear78 A) (s : ∀ q ∈ A, extra p q = 0) : Linear78 (insert p A) := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl|h
  · exact z.cross hp (a ((mem_insert.mp hj).resolve_left ne.symm)) ne
      (s j ((mem_insert.mp hj).resolve_left ne.symm))
  rcases mem_insert.mp hj with rfl|k
  · rw [inter_comm]
    exact z.cross hp (a h) ne.symm (s i h)
  exact l i h j k ne

noncomputable def bill (U : Family) (p : Edge) : ℝ :=
  17 - z.w p + ((∑ q ∈ U, extra q p : ℕ) : ℝ) * z.w p

theorem bill_nn (U : Family) (p : Edge) (hp : p ∈ z.F) : 0 ≤ z.bill U p :=
  add_nonneg (z.deficit p hp) (mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s hp)))

theorem bill_cost (U : Family) : ∑ p ∈ U, z.bill U p = z.D U + z.repeatCost U := by
  unfold bill D repeatCost
  simp only [sum_add_distrib,Nat.cast_sum,sum_mul]
  rw [sum_comm (s := U) (t := U) (f := fun p q => (extra q p:ℝ)*z.w p)]

def neighbors (A : Family) (p : Edge) := A.filter fun q => 1 ≤ extra p q

theorem degree_bill {A U : Family} (a : A ⊆ z.F) (u : A ⊆ U) (p : Edge) (hp : p ∈ A)
    (k : ℕ) (many : k ≤ (neighbors A p).card) :
    17 - z.w p + (k:ℝ)*z.w p ≤ z.bill U p := by
  have c : k ≤ ∑ q ∈ U, extra q p := calc
    _ ≤ ∑ _q ∈ neighbors A p, 1 := by simpa using many
    _ ≤ ∑ q ∈ neighbors A p, extra q p :=
      sum_le_sum fun q h => by rw [ef]; exact (mem_filter.mp h).2
    _ ≤ ∑ q ∈ U, extra q p := sum_le_sum_of_subset ((filter_subset _ _).trans u)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast c) (z.hw p (z.in_s (a hp))))

theorem core_bill {A U : Family} (a : A ⊆ z.F) (u : A ⊆ U)
    (k : ℕ) (many : ∀ p ∈ A, k ≤ (neighbors A p).card) :
    17*k*(A.card:ℝ) ≤ (∑ p ∈ A, z.bill U p) + ((k:ℝ)-1)*z.D A := by
  have h := sum_le_sum (s := A) fun p hp => show 17*(k:ℝ) ≤ z.bill U p + ((k:ℝ)-1)*(17-z.w p) by
    linarith [z.degree_bill a u p hp k (many p hp)]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h
  exact (mul_comm _ _).le.trans h

end Stars15.Frame78
