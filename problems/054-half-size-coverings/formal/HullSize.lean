import RowSpan

/-! The number of edits dominates the number of nonzero equations
with rows of the wrong size. This counts distinct blocks. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

def wrong (k : ℕ) : Finset (N × Bit) := (indices N).filter fun z => (L.row z).card ≠ k

theorem wrong_le (hp : Fintype.card P = 2 * k) (hn : Fintype.card N = 2 ^ t)
    (ht : 2 ≤ t) (cap : t ≤ k) (density : k < 2 ^ (t - 1))
    (cov : Covering F k t) :
    (L.wrong k).card ≤ (L.edits F).card := by
  classical
  have hs : Serves (univ : Finset P) k t F.card :=
    ⟨F, le_rfl, fun B h => ⟨subset_univ _, cov.1 B h⟩, fun T _ => cov.2 T⟩
  have base := lower hs (by rw [card_univ, hp]) ht cap density
  let ok := (indices N).filter fun z => (L.row z).card = k
  have inc : F ⊆ L.edits F ∪ ok.image L.row := by
    intro B hb
    by_cases he : L.Exact B
    · obtain ⟨z, hz, rfl⟩ := he
      exact mem_union_right _ (mem_image_of_mem L.row
        (mem_filter.mpr ⟨(index_iff z).mpr hz, cov.1 _ hb⟩))
    · exact mem_union_left _ (L.mem_edits.mpr ⟨hb, he⟩)
  have hi : F.card ≤ (L.edits F).card + ok.card :=
    (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have sum : ok.card + (L.wrong k).card = 2 ^ (t + 1) - 2 :=
    (card_filter_add_card_filter_not (s := indices N)
      (fun z => (L.row z).card = k)).trans (indexCount hn)
  omega

omit [DecidableEq N] in
theorem agreement (T : Finset P) (p : P) :
    (L.sol T).card + (if p ∈ L.hull T then (L.sol T).card else 0) ≤
      2 * ((L.sol T).filter fun z => p ∈ L.row z).card := by
  classical
  by_cases yes : p ∈ L.hull T
  · rw [ite_eq_left yes, filter_true_of_mem (L.mem_hull.mp yes), two_mul]
  rw [ite_eq_right yes, add_zero, two_mul]
  have miss := mt L.mem_hull.mpr yes
  push Not at miss
  obtain ⟨w, hw, bad⟩ := miss
  have neq : L.val w.1 p ≠ w.2 := fun he => bad (L.mem_row.mpr he)
  have le : ((L.sol T).filter fun z => p ∉ L.row z).card ≤
      ((L.sol T).filter fun z => p ∈ L.row z).card := by
    refine card_le_card_of_injOn (· + w) ?_ (fun _ _ _ _ he => add_right_cancel he)
    intro z hz
    obtain ⟨hs, hq⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨L.mem_sol.mpr ?_, L.mem_row.mpr ?_⟩
    · intro x hx
      apply L.mem_row.mpr
      simp only [Prod.fst_add, Prod.snd_add, L.add,
        L.mem_row.mp (L.mem_sol.mp hs hx), L.mem_row.mp (L.mem_sol.mp hw hx)]
    · rw [Prod.fst_add, Prod.snd_add, L.add]
      have law : ∀ a b c d : Bit, c ≠ d → a ≠ b → a + c = b + d := by decide
      exact law _ _ _ _ neq (mt L.mem_row.mpr hq)
  have split := card_filter_add_card_filter_not (s := L.sol T) (fun z => p ∈ L.row z)
  omega


end System

end BinaryCover

/-! Count agreeing equation-person pairs in both orders. No assumption
of distinct labels or full affine dimension is needed. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

theorem hullBound (hp : Fintype.card P = 2 * k) (hw : (L.wrong k).card ≤ D)
    (T : Finset P) : (L.hull T).card * (L.sol T).card ≤ 2 * k * (D + 1) := by
  classical
  let W := insert (0, 0) (L.wrong k)
  have sub : ((L.sol T).filter fun z => z ∈ W) ⊆ W := fun _ h => (mem_filter.mp h).2
  have cap (z : N × Bit) : (L.row z).card ≤ k + if z ∈ W then k else 0 := by
    by_cases yes : z ∈ W
    · rw [ite_eq_left yes, ← two_mul, ← hp]
      exact card_le_univ _
    rw [ite_eq_right yes, add_zero]
    by_cases hz : z.1 = 0
    · have nu : z.2 ≠ 0 := fun hu => yes (mem_insert.mpr (Or.inl (Prod.ext hz hu)))
      have hr : L.row z = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p h => nu ?_
        simpa [hz, L.at_zero] using (L.mem_row.mp h).symm
      simp [hr]
    by_contra! large
    exact yes (mem_insert_of_mem (mem_filter.mpr ⟨(index_iff z).mpr hz, large.ne'⟩))
  have upper : ∑ z ∈ L.sol T, (L.row z).card ≤ (L.sol T).card * k + (D + 1) * k := by
    refine (sum_le_sum (fun z _ => cap z)).trans ?_
    simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hw 1))
  have low : 2 * k * (L.sol T).card + (L.hull T).card * (L.sol T).card ≤
      2 * ∑ z ∈ L.sol T, (L.row z).card := by
    have ha := sum_le_sum (s := univ) (fun p _ => L.agreement T p)
    have ep (p : P) : ((L.sol T).filter fun z => p ∈ L.row z).card =
        ∑ z ∈ L.sol T, if p ∈ L.row z then 1 else 0 := by
      rw [← sum_filter]
      simp
    have ez (z : N × Bit) : (∑ p : P, if p ∈ L.row z then 1 else (0 : ℕ)) = (L.row z).card := by
      rw [← sum_filter]
      simp
    simp only [ep, sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, card_univ, hp] at ha
    rw [sum_comm (s := (univ : Finset P)) (t := L.sol T)] at ha
    simp only [ez, ← sum_filter, sum_const, Nat.nsmul_eq_mul,
      filter_mem_eq_inter, univ_inter] at ha
    exact ha
  nlinarith

theorem smallHull (hp : Fintype.card P = 2 * k) (hn : Fintype.card N = 2 ^ t)
    (hw : (L.wrong k).card ≤ D) (room : 64 * (D + 1) ^ 2 * 2 ^ (3 * s) ≤ 2 ^ t)
    {T : Finset P} (free : L.Free T) (size : T.card ≤ 3 * s) :
    64 * (D + 1) * (L.hull T).card ≤ k := by
  have size' := Nat.pow_le_pow_right (n := 2) (by decide) size
  have sol : 64 * (D + 1) ^ 2 * 2 ≤ (L.sol T).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ T.card from Nat.pow_pos (by decide))
    unfold Free at free
    rw [free, hn, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right 2 ((Nat.mul_le_mul_left _ size').trans room)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (D + 1) * 2 by omega)
  calc
    _ = (L.hull T).card * (64 * (D + 1) ^ 2 * 2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ sol).trans (L.hullBound hp hw T)
    _ = _ := by ring

end System

end BinaryCover

/-! Choose each new person from outside the affine span. Averaging over
eligible people bounds the number of blocks that survive this choice. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

structure Control (F : Finset (Finset P)) (k t s D : ℕ) : Prop where
  hp : Fintype.card P = 2 * k
  hn : Fintype.card N = 2 ^ t
  strength : t ≤ k
  positive : 0 < k
  escape : D * 24 ^ s < 25 ^ s
  space : 64 * (D + 1) ^ 2 * 2 ^ (3 * s) ≤ 2 ^ t
  wrong : (L.wrong k).card ≤ D
  cov : Covering F k t
  edited : (L.edits F).card ≤ D

def hits (G : Finset (Finset P)) (T : Finset P) : ℕ :=
  (G.filter fun B => T ⊆ B).card

omit [Fintype P] in
theorem hits_mono {G : Finset (Finset P)} {T U : Finset P} (h : T ⊆ U) :
    hits G U ≤ hits G T := by
  refine card_le_card fun B hb => ?_
  obtain ⟨hB, sub⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hB, h.trans sub⟩

omit [Fintype P] in
theorem hits_zero {G : Finset (Finset P)} {T : Finset P} :
    hits G T = 0 ↔ ∀ B ∈ G, ¬T ⊆ B := by
  simp [hits, eq_empty_iff_forall_notMem]

omit [Fintype P] in
private theorem average {G : Finset (Finset P)} {T U : Finset P} {a b : ℕ} (pos : 0 < U.card)
    (cap : ∀ B ∈ G, a * (U ∩ B).card ≤ b * U.card) :
    ∃ x ∈ U, a * hits G (insert x T) ≤ b * hits G T := by
  let H := G.filter fun B => T ⊆ B
  let d := fun x => a * hits G (insert x T)
  have degree (x : P) : hits G (insert x T) = ∑ B ∈ H, if x ∈ B then 1 else 0 := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
    unfold hits
    congr 1
    ext B
    simp [insert_subset_iff, H, and_left_comm, and_comm, and_assoc]
  have up : ∑ x ∈ U, d x ≤ U.card * (b * hits G T) := by
    calc
      _ = ∑ B ∈ H, a * (U ∩ B).card := by
        simp only [d, degree, ← mul_sum]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun B _ => ?_
        rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one, filter_mem_eq_inter]
      _ ≤ ∑ _B ∈ H, b * U.card := sum_le_sum fun B h => cap B (mem_filter.mp h).1
      _ = _ := by
        change (∑ _B ∈ H, b * U.card) = U.card * (b * H.card)
        rw [sum_const, Nat.nsmul_eq_mul]
        ring
  obtain ⟨x, hx, best⟩ := exists_min_image U d (card_pos.mp pos)
  refine ⟨x, hx, Nat.le_of_mul_le_mul_left ?_ pos⟩
  calc
    _ = ∑ _y ∈ U, d x := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum best).trans up

omit [DecidableEq N] in
theorem advance {G : Finset (Finset P)} {T A : Finset P} {i a b : ℕ}
    (h : L.Free T) (sub : T ⊆ A)
    (step : ∀ S : Finset P, L.Free S → S.card < T.card + i →
      0 < (A \ L.hull S).card ∧
        ∀ B ∈ G, a * ((A \ L.hull S) ∩ B).card ≤ b * (A \ L.hull S).card) :
    ∃ U : Finset P, L.Free U ∧ T ⊆ U ∧ U ⊆ A ∧ U.card = T.card + i ∧
      a ^ i * hits G U ≤ b ^ i * hits G T := by
  induction i with
  | zero => exact ⟨T, h, Subset.rfl, sub, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨U, hu, tu, ua, sz, old⟩ := ih fun S hf hs => step S hf (by omega)
    obtain ⟨pos, cap⟩ := step U hu (by omega)
    obtain ⟨x, hx, best⟩ := average (T := U) pos cap
    obtain ⟨ha, out⟩ := mem_sdiff.mp hx
    have miss : x ∉ U := fun he => out (L.self_subset U he)
    refine ⟨insert x U, L.free_insert hu out, tu.trans (subset_insert _ _),
      insert_subset ha ua, by rw [card_insert_of_notMem miss, sz]; omega, ?_⟩
    rw [pow_succ, pow_succ' b, Nat.mul_assoc, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ best).trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ old)

end System

end BinaryCover
