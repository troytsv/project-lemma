import TTOpposite
import TTOne

/-!
A position chooses one signed coordinate and pays its entire cost there.
This generalizes the two signs in Li, Ling, Sun and Zhu, Lemma 3.1.
Keep the same lift of each axis for both signs.
-/

namespace TwoTests

open Finset

universe u h l

section Signed

variable {J H : Type*} [DecidableEq J] [AddCommGroup H] {N : ℕ}

private def load (p : ℕ) (v : Fin N → J → ℕ) (f : Fin N → J)
    (s : Finset (Fin N)) (j : J) : ℕ :=
  ∑ i ∈ s.filter (fun i => f i = j), p ^ v i j

private theorem smaller (p : ℕ) (v : Fin N → J → ℕ) (f : Fin N → J)
    {s t : Finset (Fin N)} (h : s ⊆ t) (j : J) :
    load p v f s j ≤ load p v f t j :=
  sum_le_sum_of_subset (filter_subset_filter _ h)

private theorem charged (p : ℕ) (v : Fin N → J → ℕ) (f : Fin N → J)
    (s : Finset (Fin N)) {i : Fin N} (hi : i ∈ s) :
    p ^ v i (f i) ≤ load p v f s (f i) :=
  single_le_sum (f := fun k => p ^ v k (f i)) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨hi, rfl⟩)

private theorem axes_total [Fintype J] (p : ℕ) (v : Fin N → J → ℕ) (f : Fin N → J)
    (y : J → H) (s : Finset (Fin N)) :
    (∑ i ∈ s, p ^ v i (f i) • y (f i)) = ∑ j, load p v f s j • y j := by
  rw [← sum_fiberwise s f]
  refine sum_congr rfl fun j _ => ?_
  unfold load
  rw [← sum_nsmul_assoc]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- Read a nonnegative coefficient of a lifted sum, assuming only the axis images. -/
private theorem axis_read [Fintype J] (p : ℕ) (a : J → ℕ)
    (A : H →+ ((j : J) → ZMod (p ^ a j))) (y : J → H)
    (hy : ∀ j k, A (y j) k = if j = k then 1 else 0) (c : J → ℕ) (j : J) :
    A (∑ k, c k • y k) j = (c j : ZMod (p ^ a j)) := by
  rw [map_sum, Finset.sum_apply, sum_eq_single j]
  · rw [map_nsmul]
    change c j • A (y j) j = _
    rw [hy, ite_eq_left rfl, nsmul_one]
  · intro k _ h
    rw [map_nsmul]
    change c k • A (y k) j = 0
    rw [hy, ite_eq_right h, smul_zero]
  · exact fun h => (h (mem_univ j)).elim

private theorem signed_obstruction [Fintype J] (p : ℕ) (hp : p.Prime) (a : J → ℕ)
    (A : H →+ ((j : J) → ZMod (p ^ a j))) (ha : Function.Surjective A)
    (v : Fin N → J → ℕ) (T : Finset (Fin N)) (f : Fin N → J)
    (fit : ∀ j, load p v f T j ≤ p ^ a j - 1 ∧ load p v f (univ \ T) j ≤ p ^ a j - 1) :
    ∃ x : Fin N → H, (∀ i, A (x i) ≠ 0) ∧
      (∀ i j, ∃ c : ZMod (p ^ a j), A (x i) j = (p ^ v i j) • c) ∧
      ∀ s : Finset (Fin N), A (∑ i ∈ s, x i) = 0 → (∑ i ∈ s, x i) = 0 := by
  let e (j : J) : (k : J) → ZMod (p ^ a k) := fun k => if j = k then 1 else 0
  let y := fun j => Classical.choose (ha (e j))
  have hy : ∀ j k, A (y j) k = if j = k then 1 else 0 :=
    fun j k => congrFun (Classical.choose_spec (ha (e j))) k
  let z (i : Fin N) := p ^ v i (f i) • y (f i)
  let x (i : Fin N) := if i ∈ T then z i else -z i
  have coord (i : Fin N) (j : J) :
      A (z i) j = p ^ v i j • (if f i = j then (1 : ZMod (p ^ a j)) else 0) := by
    dsimp only [z]
    rw [map_nsmul]
    change p ^ v i (f i) • A (y (f i)) j = _
    rw [hy]
    by_cases hj : f i = j
    · rw [hj]
    · rw [ite_eq_right hj, smul_zero, smul_zero]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    have ub : p ^ v i (f i) ≤ p ^ a (f i) - 1 := by
      by_cases h : i ∈ T
      · exact (charged p v f T h).trans (fit (f i)).1
      · exact (charged p v f (univ \ T) (mem_sdiff.mpr ⟨mem_univ i, h⟩)).trans
          (fit (f i)).2
    have hne : A (z i) ≠ 0 := by
      intro hz
      have hj := congrFun hz (f i)
      rw [coord, ite_eq_left rfl, nsmul_one, Pi.zero_apply] at hj
      have hl : p ^ v i (f i) < p ^ a (f i) := by
        have := pow_pos hp.pos (a (f i))
        omega
      have he := congrArg ZMod.val hj
      rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at he
      exact (pow_ne_zero _ hp.ne_zero) he
    by_cases hi : i ∈ T
    · simpa only [x, ite_eq_left hi] using hne
    · simpa only [x, ite_eq_right hi, map_neg, neg_ne_zero] using hne
  · intro i j
    let d : ZMod (p ^ a j) := if f i = j then 1 else 0
    by_cases hi : i ∈ T
    · exact ⟨d, by simpa only [x, ite_eq_left hi] using coord i j⟩
    · refine ⟨-d, ?_⟩
      dsimp only [x]
      rw [ite_eq_right hi, map_neg, Pi.neg_apply, coord, smul_neg]
  · intro s hs
    let U := s.filter (fun i => i ∈ T)
    let V := s.filter (fun i => i ∉ T)
    have subU : U ⊆ T := fun _ hi => (mem_filter.mp hi).2
    have subV : V ⊆ univ \ T :=
      fun i hi => mem_sdiff.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩
    have hx : (∑ i ∈ s, x i) =
        (∑ j, load p v f U j • y j) - ∑ j, load p v f V j • y j := by
      rw [← axes_total, ← axes_total, ← sum_filter_add_sum_filter_not s (fun i => i ∈ T) x,
        sub_eq_add_neg, ← sum_neg_distrib]
      exact congrArg₂ (· + ·)
        (sum_congr (show s.filter (fun i => i ∈ T) = U from rfl)
          (fun _ hi => ite_eq_left (mem_filter.mp hi).2))
        (sum_congr (show s.filter (fun i => i ∉ T) = V from rfl)
          (fun _ hi => ite_eq_right (mem_filter.mp hi).2))
    rw [hx, map_sub, sub_eq_zero] at hs
    rw [hx, sub_eq_zero]
    refine sum_congr rfl fun j _ => ?_
    have he := congrFun hs j
    rw [axis_read p a A y hy, axis_read p a A y hy] at he
    have pos := pow_pos hp.pos (a j)
    have hu := (smaller p v f subU j).trans (fit j).1
    have hv := (smaller p v f subV j).trans (fit j).2
    have hu' : load p v f U j < p ^ a j := by omega
    have hv' : load p v f V j < p ^ a j := by omega
    have same := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv'] at same
    rw [same]

end Signed

/-- A universally successful selection is equivalent to failure of every
two-sided assignment. The assignment depends on the allowed positions. -/
theorem positions :
  ∀ {J : Type u} [Fintype J] [DecidableEq J] {H : Type h} {L : Type l}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A → (∀ z : H, p • B z = 0 → A z = 0) →
      ∀ v : Fin N → J → ℕ,
      ((∀ x : Fin N → H, (∀ i, A (x i) ≠ 0) →
        (∀ i j, ∃ c : ZMod (p ^ a j), A (x i) j = (p ^ v i j) • c) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       ¬ ∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
         (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 ∧
         (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1) := by
  intro J instJ deq H L instH instL p hp a N A B ha hk v
  constructor
  · rintro forced ⟨T, f, fit⟩
    obtain ⟨x, hx, hd, hz⟩ := signed_obstruction p hp a A ha v T f fit
    obtain ⟨s, _, hs, hn⟩ := forced x hx hd
    exact hn (by rw [hz s hs, map_zero])
  · intro hno x hx hd
    by_contra hbad
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨T, left, right⟩ := split_avoiding p a A B hk x hx hbad
    obtain ⟨g, hg⟩ := one_side p hp a N (fun i => A (x i)) v T hx hd left
    obtain ⟨r, hr⟩ := one_side p hp a N (fun i => A (x i)) v (univ \ T) hx hd right
    let f := fun i => if i ∈ T then g i else r i
    apply hno
    refine ⟨T, f, fun j => ?_⟩
    have hg' : T.filter (fun i => f i = j) = T.filter (fun i => g i = j) := by
      apply filter_congr
      intro i hi
      simp only [f, ite_eq_left hi]
    have hr' : (univ \ T).filter (fun i => f i = j) = (univ \ T).filter (fun i => r i = j) := by
      apply filter_congr
      intro i hi
      simp only [f, ite_eq_right (mem_sdiff.mp hi).2]
    rw [hg', hr']
    exact ⟨hg j, hr j⟩

end TwoTests
