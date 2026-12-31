import TTPositions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
The unweighted assignment has two copies of every coordinate slot.
This is the variable-width version of the lower example from Paper 043,
following Li, Ling, Sun and Zhu. Failure of the kernel test is separate.
-/

namespace TwoTests

open Finset

universe u h l

section Counting

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The two capacities are counted separately even though both signs
use the same coordinates. Empty coordinate sets and zero capacities are allowed. -/
private theorem unit_fit (m : J → ℕ) (N : ℕ) :
    (∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
       (T.filter (fun i => f i = j)).card ≤ m j ∧
       ((univ \ T).filter (fun i => f i = j)).card ≤ m j) ↔
      N ≤ 2 * ∑ j, m j := by
  constructor
  · rintro ⟨T, f, h⟩
    have bound (s : Finset (Fin N))
        (hs : ∀ j, (s.filter (fun i => f i = j)).card ≤ m j) : s.card ≤ ∑ j, m j := by
      calc
        s.card = ∑ j, (s.filter (fun i => f i = j)).card :=
          card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
        _ ≤ ∑ j, m j := sum_le_sum fun j _ => hs j
    have hl := bound T (fun j => (h j).1)
    have hr := bound (univ \ T) (fun j => (h j).2)
    have ht := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_fin] at ht
    omega
  · intro h
    let row (j : J) := (range (m j)).image (fun k => (j, k))
    let slots := univ.biUnion row
    have cell (j : J) (x : J × ℕ) (hx : x ∈ row j) : x.1 = j ∧ x.2 < m j := by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact ⟨rfl, mem_range.mp hk⟩
    have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint row := by
      intro j _ k _ hne
      exact disjoint_left.mpr fun x hj hk => hne ((cell j x hj).1.symm.trans (cell k x hk).1)
    have count : slots.card = ∑ j, m j := by
      dsimp only [slots]
      rw [card_biUnion hd]
      refine sum_congr rfl fun j _ => ?_
      have inj : Function.Injective (fun k : ℕ => (j, k)) :=
        fun _ _ he => congrArg Prod.snd he
      exact (card_image_of_injective _ inj).trans (card_range _)
    have hc : Fintype.card (Fin N) ≤ Fintype.card (Bool × ↥slots) := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, count]
      exact h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let T := univ.filter fun i => (e i).1 = true
    let f (i : Fin N) := (e i).2.val.1
    let pos (i : Fin N) := (e i).2.val.2
    have side (b : Bool) (s : Finset (Fin N)) (hs : ∀ i ∈ s, (e i).1 = b) (j : J) :
        (s.filter (fun i => f i = j)).card ≤ m j := by
      refine le_trans (card_le_card_of_injOn pos ?_ ?_) (card_range (m j)).le
      · intro i hi
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp (e i).2.property
        have hi' := cell k (e i).2.val hk
        have hj : f i = j := (mem_filter.mp hi).2
        exact mem_range.mpr ((hi'.1.symm.trans hj) ▸ hi'.2)
      · intro i hi r hr hir
        obtain ⟨hit, hij⟩ := mem_filter.mp hi
        obtain ⟨hrt, hrj⟩ := mem_filter.mp hr
        apply e.injective
        exact Prod.ext ((hs i hit).trans (hs r hrt).symm)
          (Subtype.ext (Prod.ext (hij.trans hrj.symm) hir))
    have hn : ∀ i ∈ univ \ T, (e i).1 = false := by
      intro i hi
      have ht : (e i).1 ≠ true :=
        fun hx => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hx⟩)
      cases he : (e i).1
      · rfl
      · exact (ht he).elim
    exact ⟨T, f, fun j =>
      ⟨side true T (fun _ hi => (mem_filter.mp hi).2) j, side false (univ \ T) hn j⟩⟩

end Counting

/-- A nonzero projection has no annihilator coprime to p. -/
private theorem multiple_of_prime {J : Type*} {p : ℕ} (hp : p.Prime)
    (a : J → ℕ) (y : (j : J) → ZMod (p ^ a j)) (hy : y ≠ 0)
    {n : ℕ} (h : n • y = 0) : p ∣ n := by
  by_contra hn
  apply hy
  funext j
  let : NeZero (p ^ a j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc := congrFun h j
  change n • y j = 0 at hc
  have co : Nat.Coprime (p ^ a j) n := (hp.coprime_iff_not_dvd.mpr hn).pow_left _
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (y j), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hc
  exact (ZMod.natCast_zmod_val (y j)).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr (co.dvd_of_dvd_mul_left hc))

/-- The kernel inclusion is necessary at every length. Under that inclusion,
counting the slots gives the sharp threshold. -/
theorem two_maps :
  ∀ {J : Type u} [Fintype J] {H : Type h} {L : Type l}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A →
      ((∀ x : Fin N → H, (∀ i, A (x i) ≠ 0) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
       ∀ z : H, p • B z = 0 → A z = 0) := by
  intro J instJ H L instH instL p hp a N A B ha
  classical
  let v : Fin N → J → ℕ := fun _ _ => 0
  constructor
  · intro hf
    have hk : ∀ z, p • B z = 0 → A z = 0 := by
      intro z hz
      by_contra hn
      obtain ⟨s, _, hs, hb⟩ := hf (fun _ => z) (fun _ => hn)
      rw [sum_const, map_nsmul] at hs hb
      obtain ⟨k, he⟩ := multiple_of_prime hp a (A z) hn hs
      apply hb
      rw [he, Nat.mul_comm p k, mul_smul, hz, smul_zero]
    refine ⟨?_, hk⟩
    have no := (positions p hp a N A B ha hk v).mp (fun x hx _ => hf x hx)
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_not_ge
    intro h
    apply no
    simpa only [v, pow_zero, ← card_eq_sum_ones] using
      (unit_fit (fun j => p ^ a j - 1) N).mpr h
  · rintro ⟨hlen, hk⟩ x hx
    have no : ¬ ∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
        (T.filter (fun i => f i = j)).card ≤ p ^ a j - 1 ∧
        ((univ \ T).filter (fun i => f i = j)).card ≤ p ^ a j - 1 :=
      fun h => (Nat.lt_of_succ_le hlen).not_ge ((unit_fit (fun j => p ^ a j - 1) N).mp h)
    refine (positions p hp a N A B ha hk v).mpr ?_ x hx ?_
    · simpa only [v, pow_zero, ← card_eq_sum_ones] using no
    · intro i j
      exact ⟨A (x i) j, by rw [show v i j = 0 from rfl, pow_zero, one_smul]⟩

end TwoTests
