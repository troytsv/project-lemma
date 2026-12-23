module

public import Lemma031.Conflict78
public import Lemma031.Slots78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

private theorem core {A U : Family} (a : A ⊆ z.F) (u : A ⊆ U) {m : ℕ} (h : Misses A m)
    (nonempty : A.Nonempty) (small : z.D A ≤ 34 ∨ 3 ≤ m ∧ z.D A ≤ 35)
    (many : ∀ p ∈ A, 2 ≤ (neighbors A p).card) :
    34*(m:ℝ) ≤ ∑ p ∈ A, z.bill U p := by
  obtain ⟨p,hp⟩ := nonempty
  have one := h {p} (singleton_subset_iff.mpr hp)
    (by intro i hi j hj ne; simp only [mem_singleton] at hi hj; exact False.elim (ne (hi.trans hj.symm)))
  rw [card_singleton] at one
  have step : 1 + (m:ℝ) ≤ A.card := by exact_mod_cast one
  have lo := z.core_bill a u 2 many
  norm_num at lo
  rcases small with sm|⟨ge,sm⟩
  · linarith
  by_cases big : m+2 ≤ A.card
  · have : (m:ℝ)+2 ≤ A.card := by exact_mod_cast big
    linarith
  have all (i : Edge) (hi : i ∈ A) : 3 ≤ (neighbors A i).card := by
    have sub : A.erase i ⊆ neighbors A i := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      refine mem_filter.mpr ⟨hj,?_⟩
      by_contra! b
      have ss : ({j} : Family) ⊆ z.F := singleton_subset_iff.mpr (a hj)
      have lin : Linear78 {j} := by
        intro x hx y hy ne
        simp only [mem_singleton] at hx hy
        exact False.elim (ne (hx.trans hy.symm))
      have he := h {i,j} (by simp [insert_subset_iff,hi,hj])
        (z.extend (a hi) ss lin (by simp [show extra i j = 0 by omega]))
      rw [card_pair ne.symm] at he
      omega
    have card := card_le_card sub
    rw [card_erase_of_mem hi] at card
    omega
  have bound := z.core_bill a u 3 all
  have : (3:ℝ) ≤ m := by exact_mod_cast ge
  norm_num at bound
  linarith

/-- Isolated rows and leaves reduce the problem without a matching theorem.
    The remaining graph is paid for by the degree bound. -/
theorem peel {A U : Family} (a : A ⊆ z.F) (u : A ⊆ U) {m : ℕ} (h : Misses A m)
    (small : z.D A ≤ 34 ∨ 3 ≤ m ∧ z.D A ≤ 35) :
    34*(m:ℝ) ≤ ∑ p ∈ A, z.bill U p := by
  induction A using Finset.strongInductionOn generalizing m with | _ A ih
  by_cases mz : m = 0
  · subst m
    simpa using (sum_nonneg (s := A) fun p hp => z.bill_nn U p (a hp))
  have ne : A.Nonempty := by
    have := h ∅ (empty_subset _) (by simp [Linear78])
    rw [card_empty] at this
    exact card_pos.mp (by omega)
  by_cases many : ∀ p ∈ A, 2 ≤ (neighbors A p).card
  · exact z.core a u h ne small many
  push Not at many
  obtain ⟨p,hp,few⟩ := many
  have drop := erase_ssubset hp
  have ap := (erase_subset p A).trans a
  rcases (show (neighbors A p).card = 0 ∨ (neighbors A p).card = 1 by omega) with no|one
  · have hm : Misses (A.erase p) m := by
      intro L sub lin
      have nohit (q : Edge) (hq : q ∈ L) : extra p q = 0 := by
        by_contra! bad
        have pos : 0 < (neighbors A p).card :=
          card_pos.mpr ⟨q,mem_filter.mpr ⟨(mem_erase.mp (sub hq)).2,by omega⟩⟩
        omega
      have asub : L ⊆ A := sub.trans (erase_subset _ _)
      have hh := h (insert p L) (insert_subset hp asub) (z.extend (a hp) (asub.trans a) lin nohit)
      rw [card_insert_of_notMem (fun m => notMem_erase p A (sub m))] at hh
      rw [card_erase_of_mem hp]; omega
    have l := z.d_mono (erase_subset p A) a
    have sm : z.D (A.erase p) ≤ 34 ∨ 3 ≤ m ∧ z.D (A.erase p) ≤ 35 :=
      small.imp (le_trans l) (fun k => ⟨k.1,l.trans k.2⟩)
    rw [← add_sum_erase _ _ hp]
    exact (ih _ drop ap ((erase_subset _ _).trans u) hm sm).trans (le_add_of_nonneg_left (z.bill_nn U p (a hp)))
  obtain ⟨q,eq⟩ := card_eq_one.mp one
  have mb : q ∈ neighbors A p := by rw [eq]; simp
  obtain ⟨hq,hit⟩ := mem_filter.mp mb
  have nq : q ≠ p := by rintro rfl; simp [extra] at hit
  have he := mem_erase.mpr ⟨nq,hq⟩
  let B := (A.erase p).erase q
  have hb : B ⊆ A.erase p := erase_subset _ _
  have lose : z.D A = (17-z.w p)+(17-z.w q)+z.D B := by
    rw [D,← add_sum_erase _ _ hp,← add_sum_erase _ _ he,← add_assoc];rfl
  have sm : z.D B ≤ 34 := by
    have := z.conflict p q (a hp) (a hq) hit
    rcases small with l|l <;> linarith
  have hm : Misses B (m-1) := by
    intro L sub lin
    have sub' := sub.trans hb
    have nohit (r : Edge) (hr : r ∈ L) : extra p r = 0 := by
      by_contra! bad
      have mx : r ∈ neighbors A p :=
        mem_filter.mpr ⟨(mem_erase.mp (sub' hr)).2,by omega⟩
      rw [eq,mem_singleton] at mx
      exact (mem_erase.mp (sub hr)).1 mx
    have asub : L ⊆ A := sub'.trans (erase_subset _ _)
    have hh := h (insert p L) (insert_subset hp asub) (z.extend (a hp) (asub.trans a) lin nohit)
    rw [card_insert_of_notMem (fun m => notMem_erase p A (sub' m))] at hh
    unfold B
    rw [card_erase_of_mem he,card_erase_of_mem hp]; omega
  have rem := ih B (ssubset_iff_of_subset (hb.trans (erase_subset _ _)) |>.mpr
    ⟨p,hp,fun k => notMem_erase p A (hb k)⟩) (hb.trans ap) (hb.trans ((erase_subset _ _).trans u)) hm (.inl sm)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at rem
  have p1 := z.degree_bill a u p hp 1 one.ge
  have q1 := z.degree_bill a u q hq 1 (card_pos.mpr
    ⟨p,mem_filter.mpr ⟨hp,by rw [ef]; exact hit⟩⟩)
  norm_num at p1 q1
  rw [← add_sum_erase _ _ hp,← add_sum_erase _ _ he]
  unfold B at rem
  linarith only [p1,q1,rem]

theorem deficit_floor {A : Family} (a : A ⊆ z.F) {m : ℕ} (h : Misses A m)
    (m4 : m ≤ 4) : 17*(m:ℝ) ≤ 2*z.D A := by
  by_cases small : z.D A ≤ 34
  · have t := z.peel a Subset.rfl h (.inl small)
    rw [z.bill_cost] at t
    linarith [z.pay A a,z.high_nonneg A]
  have : (m:ℝ) ≤ 4 := by exact_mod_cast m4
  linarith

theorem global_floor (m : ℕ) (m4 : m ≤ 4) (t : 8+m ≤ z.F.card) :
    17*(m:ℝ) ≤ 2*z.D z.F := by
  apply z.deficit_floor Subset.rfl _ m4
  intro B b l
  exact le_trans (Nat.add_le_add_right (z.no_nine b l) _) t

end Stars15.Frame78
