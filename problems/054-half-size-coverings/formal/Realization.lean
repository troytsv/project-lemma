import RowSpan

/-! The separate charges can be realized by a cover with at most three
nonexact blocks per unit of excess. Duplications only decrease these counts. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N]
    {k v t E b D : ℕ}

def System.Drawn (L : System P N) (v k t b D : ℕ) (F : Finset (Finset P)) : Prop :=
  Fintype.card P = v ∧ Fintype.card N = 2 ^ t ∧ Covering F k t ∧ F.card ≤ b ∧
    (L.edits F).card ≤ D

def Nearby (v k t b D : ℕ) : Prop :=
  ∃ (P N : Type) (fp : Fintype P) (gn : AddCommGroup N) (fn : Fintype N)
    (L : @System P N gn) (F : Finset (Finset P)), @System.Drawn P N fp gn fn L v k t b D F

theorem Nearby.bound (plan : Nearby v k t b D) : Bound v k t b := by
  obtain ⟨P, N, fp, gn, fn, L, F, hp, _, cov, le, _⟩ := plan
  intro X U hu
  exact transport hp (k := k) (t := t) (b := b)
    ⟨F, le, fun B hb => ⟨subset_univ _, cov.1 B hb⟩, fun T _ => cov.2 T⟩ U hu

def allowance (L : System P N) (k : ℕ) (a : N × Bit → ℕ) (z : N × Bit) : ℕ :=
  if (L.row z).card = k then 0 else 1 + a z

theorem totalAllowance [DecidableEq N] (L : System P N) (hp : Fintype.card P = 2 * k)
    (ht : 0 < t) (hk : t ≤ k) {a : N × Bit → ℕ} (sep : Separate L.val k t a) :
    ∑ z ∈ indices N, allowance L k a z ≤ 3 * extra a := by
  rw [totalPrice, extra, extra, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have both : (L.row (n, 0)).card + (L.row (n, 1)).card = 2 * k :=
    (sides (L.val n)).trans hp
  have high (u : Bit) (big : k < (L.row (n, u)).card) : t ≤ a (n, u) := by
    have h := missing (sep n (mem_erase.mp hn).1 u big) hk big
    omega
  have ha := high 0
  have hb := high 1
  unfold allowance
  split <;> split <;> omega

theorem Budget.realize (plan : Budget (2 * k) k t E) (ht : 0 < t) (hk : t ≤ k) :
    Nearby (2 * k) k t (2 ^ (t + 1) - 2 + E) (3 * E) := by
  classical
  obtain ⟨P, N, fp, gn, fn, dn, f, a, hp, hn, add, sep, price⟩ := plan
  let L : System P N := ⟨f, add⟩
  have single (z : N × Bit) (hi : z ∈ indices N) :
      ∃ A : Finset (Finset P), A.card ≤ 1 + a z ∧
        (L.edits A).card ≤ allowance L k a z ∧ (∀ B ∈ A, B.card = k) ∧
        ∀ T : Finset P, T ⊆ L.row z → T.card = t → ∃ B ∈ A, T ⊆ B := by
    by_cases eq : (L.row z).card = k
    · have exactR : L.Exact (L.row z) := ⟨z, (index_iff z).mp hi, rfl⟩
      exact ⟨{L.row z}, by simp, by
        have nil : L.edits {L.row z} = ∅ := by
          ext B
          simp [L.mem_edits]
          intro hb
          exact hb.symm ▸ exactR
        simp [nil], by simpa using eq,
        fun _ inc _ => ⟨_, mem_singleton_self _, inc⟩⟩
    rw [allowance, ite_eq_right eq]
    by_cases hb : k < (L.row z).card
    · obtain ⟨A, ha, hs, hc⟩ := sep z.1 ((index_iff z).mp hi) z.2 hb
      exact ⟨A, ha, (card_filter_le _ _).trans ha, fun B hB => (hs B hB).2, hc⟩
    · obtain ⟨B, hB, _, he⟩ := exists_subsuperset_card_eq (subset_univ (L.row z))
        (not_lt.mp hb) (by rw [card_univ, hp]; omega)
      exact ⟨{B}, by simp, (card_filter_le _ _).trans (by simp), by simpa using he,
        fun _ inc _ => ⟨B, mem_singleton_self _, inc.trans hB⟩⟩
  choose! A ha he hs hc using single
  let F := (indices N).biUnion A
  refine ⟨P, N, fp, gn, fn, L, F, hp, hn, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro B hb
    obtain ⟨z, hi, hB⟩ := mem_biUnion.mp hb
    exact hs z hi B hB
  · intro T hT
    obtain ⟨z, hi, hsub⟩ := through f hn add ht T hT
    obtain ⟨B, hb, inc⟩ := hc z hi T hsub hT
    exact ⟨B, mem_biUnion.mpr ⟨z, hi, hb⟩, inc⟩
  · calc
      _ ≤ ∑ z ∈ indices N, (A z).card := card_biUnion_le
      _ ≤ ∑ z ∈ indices N, (1 + a z) := sum_le_sum ha
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, indexCount hn, totalPrice]
        exact Nat.add_le_add_left price _
  · have sub : L.edits F ⊆ (indices N).biUnion (fun z => L.edits (A z)) := by
      intro B hb
      obtain ⟨hB, bad⟩ := L.mem_edits.mp hb
      obtain ⟨z, hi, inA⟩ := mem_biUnion.mp hB
      exact mem_biUnion.mpr ⟨z, hi, L.mem_edits.mpr ⟨inA, bad⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum he).trans
      ((totalAllowance L hp ht hk sep).trans (Nat.mul_le_mul_left 3 price))))

theorem Budget.near {m g E : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (h : Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E) :
    Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E)
      (3 * E) := by
  have v : g * 2 ^ m = 2 * (g * 2 ^ (m - 1)) := by
    rw [Nat.mul_left_comm 2, ← pow_succ', Nat.sub_add_cancel hm]
  rw [v] at h ⊢
  have plan := h.realize (by omega) (room hg hm)
  rwa [Nat.sub_add_cancel (show 1 ≤ m + g by omega)] at plan

end BinaryCover
