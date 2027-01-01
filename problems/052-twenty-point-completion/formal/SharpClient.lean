import TwentyClient
import ThirtyClient

namespace Twenty
open Finset

theorem opt_degree {C : Family} (h : Opt C) (x : Fin 20) : degAt C x = 12 := by
  have cap : ∀ y ∈ (univ : Row), (through C y).card ≤ 12 := fun y _ => (link h.2 y).1
  have eq : (∑ y : Fin 20, (through C y).card) = ∑ _ ∈ (univ : Row), (12 : ℕ) := by
    rw [total_degree h.2, h.1, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact (sum_eq_sum_iff_of_le cap).mp eq x (mem_univ x)

private theorem isolated {C D : Family} (h : Opt C) (few : (C \ D).card ≤ 3)
    (R : Row) (hr : R ∈ C \ D) :
    ∃ x ∈ R, through C x \ through D x = {R} := by
  let N := (C \ D).erase R
  have rc := (mem_sdiff.mp hr).1
  have rd := (mem_sdiff.mp hr).2
  have n : N.card ≤ 2 := by
    unfold N
    rw [card_erase_of_mem hr]
    omega
  have small : ∀ A ∈ N, (R ∩ A).card ≤ 2 := by
    intro A ha
    obtain ⟨ne, ar⟩ := mem_erase.mp ha
    exact h.2.2 R rc A (mem_sdiff.mp ar).1 ne.symm
  have some_zero : ∃ x ∈ R, (through N x).card = 0 := by
    by_contra no
    have pos : ∀ x ∈ R, 1 ≤ (through N x).card := by
      intro x hx
      exact Nat.one_le_iff_ne_zero.mpr (fun z => no ⟨x, hx, z⟩)
    have left := sum_le_sum pos
    have right := sum_le_sum small
    rw [incidences, sum_const, Nat.nsmul_eq_mul, h.2.1 R rc] at left
    rw [sum_const, Nat.nsmul_eq_mul] at right
    omega
  obtain ⟨x, hx, zero⟩ := some_zero
  refine ⟨x, hx, ?_⟩
  ext A
  rw [mem_singleton, mem_sdiff, mem_through, mem_through]
  constructor
  · rintro ⟨⟨ac, ax⟩, ad⟩
    by_contra ne
    have z : A ∈ through N x := mem_through.mpr
      ⟨mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨ac, fun d => ad ⟨d, ax⟩⟩⟩, ax⟩
    rw [card_eq_zero.mp zero] at z
    exact notMem_empty _ z
  · rintro rfl
    exact ⟨⟨rc, hx⟩, fun p => rd p.1⟩

private theorem distinguishing_row {C D : Family} (h : Opt C)
    (few : (C \ D).card ≤ 3) {a b : Fin 20} (ne : b ≠ a) :
    ∃ B ∈ C ∩ D, a ∈ B ∧ b ∉ B := by
  by_contra no
  have sub : through C a ⊆ (C \ D) ∪ through (through C a) b := by
    intro B hb
    obtain ⟨bc, ab⟩ := mem_through.mp hb
    by_cases d : B ∈ D
    · have bB : b ∈ B := by
        by_contra miss
        exact no ⟨B, mem_inter.mpr ⟨bc,d⟩, ab, miss⟩
      exact mem_union_right _ (mem_through.mpr ⟨hb, bB⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨bc,d⟩)
  have lt := (card_le_card sub).trans (card_union_le _ _)
  have p := pair_bound h.2 a b (mem_erase.mpr ⟨ne, mem_univ _⟩)
  have f : (through C a).card = 12 := opt_degree h a
  omega

private theorem one_loss {C D : Family} (c : Opt C) (d : Opt D)
    {x : Fin 20} {R S : Row} (rc : R ∈ C) (rd : R ∉ D) (xr : x ∈ R)
    (xs : x ∈ S) (gain : through D x \ through C x = {S}) :
    (R \ S).card ≤ 1 := by
  have sub : R \ S ⊆ highs C x ∩ R := by
    intro a ha
    obtain ⟨ar, miss⟩ := mem_sdiff.mp ha
    have ne : a ≠ x := by rintro rfl; exact miss xs
    have ao : a ∈ other x := mem_erase.mpr ⟨ne, mem_univ _⟩
    have inc : insert R (through (through D x) a) ⊆ through (through C x) a := by
      intro B hb
      rcases mem_insert.mp hb with rfl | db
      · exact mem_through.mpr ⟨mem_through.mpr ⟨rc,xr⟩, ar⟩
      obtain ⟨dx, ab⟩ := mem_through.mp db
      refine mem_through.mpr ⟨?_, ab⟩
      by_contra nc
      have t : B ∈ through D x \ through C x := mem_sdiff.mpr ⟨dx, nc⟩
      rw [gain, mem_singleton] at t
      exact miss (t ▸ ab)
    have fresh : R ∉ through (through D x) a :=
      fun z => rd (mem_through.mp (mem_through.mp z).1).1
    have up := card_le_card inc
    rw [card_insert_of_notMem fresh] at up
    have lo : 3 ≤ (through (through D x) a).card :=
      full_lower d.2 (full_mem.mpr (opt_degree d x)) a ao
    have hi := pair_bound c.2 x a ao
    refine mem_inter.mpr ⟨high_mem.mpr ⟨ne, ?_⟩, ar⟩
    unfold coDeg
    omega
  exact (card_le_card sub).trans (le_of_eq ((star_full c.2 x
    (full_mem.mpr (opt_degree c x))).one R (mem_through.mpr ⟨rc, xr⟩)))

/-- Three lost blocks cannot account for a different optimum on the same points. -/
theorem common_bound {C D : Family} (c : Opt C) (d : Opt D) (ne : C ≠ D) :
    (C ∩ D).card ≤ 36 := by
  have sub : ¬ C ⊆ D := fun h => ne (eq_of_subset_of_card_le h (by rw [c.1, d.1]))
  obtain ⟨R, rc, rd⟩ := not_subset.mp sub
  by_contra large
  have few : (C \ D).card ≤ 3 := by
    have p := card_sdiff_add_card_inter C D
    rw [c.1] at p
    omega
  obtain ⟨x, xr, loss⟩ := isolated c few R (mem_sdiff.mpr ⟨rc, rd⟩)
  have one : (through D x \ through C x).card = 1 := by
    have t := card_sdiff_add_card_inter (through C x) (through D x)
    have u := card_sdiff_add_card_inter (through D x) (through C x)
    rw [loss, card_singleton, inter_comm] at t
    have p : (through C x).card = 12 := opt_degree c x
    have q : (through D x).card = 12 := opt_degree d x
    omega
  obtain ⟨S, gain⟩ := card_eq_one.mp one
  have s : S ∈ through D x \ through C x := by rw [gain]; exact mem_singleton_self _
  obtain ⟨ds, xs⟩ := mem_through.mp (mem_sdiff.mp s).1
  have sc : S ∉ C := fun z => (mem_sdiff.mp s).2 (mem_through.mpr ⟨z,xs⟩)
  have hit := one_loss c d rc rd xr xs gain
  have nsub : ¬ R ⊆ S := by
    intro h
    have e := eq_of_subset_of_card_le h (by rw [c.2.1 R rc, d.2.1 S ds])
    exact rd (e.symm ▸ ds)
  obtain ⟨a, ar, aS⟩ := not_subset.mp nsub
  have r : R \ S = {a} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ar,aS⟩)) (by rw [card_singleton]; omega)).symm
  have other_one : (S \ R).card = 1 := by
    have u := card_sdiff_add_card_inter R S
    have v := card_sdiff_add_card_inter S R
    rw [r, card_singleton, c.2.1 R rc, inter_comm] at u
    rw [d.2.1 S ds] at v
    exact Nat.add_right_cancel (v.trans u.symm)
  obtain ⟨b, sb⟩ := card_eq_one.mp other_one
  have bs : b ∈ S := (mem_sdiff.mp (show b ∈ S \ R by rw [sb]; simp)).1
  have ba : b ≠ a := fun e => aS (e ▸ bs)
  obtain ⟨B, hb, ab, bn⟩ := distinguishing_row c few ba
  obtain ⟨bc, bd⟩ := mem_inter.mp hb
  have er : (B ∩ R).erase a = B ∩ S := by
    ext y
    constructor
    · intro hy
      obtain ⟨diff, yi⟩ := mem_erase.mp hy
      obtain ⟨yb, yr⟩ := mem_inter.mp yi
      refine mem_inter.mpr ⟨yb, ?_⟩
      by_contra ns
      have v : y ∈ R \ S := mem_sdiff.mpr ⟨yr,ns⟩
      rw [r, mem_singleton] at v
      exact diff v
    · intro hy
      obtain ⟨yb, ys⟩ := mem_inter.mp hy
      refine mem_erase.mpr ⟨fun e => aS (e ▸ ys), mem_inter.mpr ⟨yb, ?_⟩⟩
      by_contra nr
      have v : y ∈ S \ R := mem_sdiff.mpr ⟨ys,nr⟩
      rw [sb, mem_singleton] at v
      exact bn (v ▸ yb)
  have p := even_meet c B bc R rc (fun e => rd (e ▸ bd))
  have q := even_meet d B bd S ds (fun e => sc (e ▸ bc))
  have mem : a ∈ B ∩ R := mem_inter.mpr ⟨ab,ar⟩
  have cp := card_pos.mpr ⟨a,mem⟩
  rw [← er, card_erase_of_mem mem] at q
  omega

theorem agreement : (mixedCode ∩ plainCode).card = 36 := by
  have ne : mixedCode ≠ plainCode := by
    intro h
    apply separate mixed_sum plain_test
    exact ⟨Equiv.refl _, by intro B; simp [h]⟩
  exact le_antisymm (common_bound mixed_opt plain_opt ne) common_lower

end Twenty

namespace ReadAgreement
theorem limit (C D : Finset (Finset (Fin 20)))
    (cs : C.card = 40) (ds : D.card = 40)
    (six : ∀ B ∈ C, B.card = 6) (six' : ∀ B ∈ D, B.card = 6)
    (cap : ∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2)
    (cap' : ∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2)
    (different : C ≠ D) : (C ∩ D).card ≤ 36 :=
  Twenty.common_bound ⟨cs, six, cap⟩ ⟨ds, six', cap'⟩ different

theorem example_pair : (Twenty.mixedCode ∩ Twenty.plainCode).card = 36 :=
  Twenty.agreement
end ReadAgreement

/- The obstruction is maximal under inclusion. Every single new six-set fails. -/
namespace ReadSharp

def Verdict (n : ℕ) : Prop :=
  ∃ C : Finset (Finset (Fin 20)), C.card = n ∧
    (∀ B ∈ C, B.card = 6) ∧
    (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) ∧
    ∀ D : Finset (Fin 20), D ∉ C →
      ¬ ((∀ B ∈ insert D C, B.card = 6) ∧
        (∀ B ∈ insert D C, ∀ A ∈ insert D C, B ≠ A → (B ∩ A).card ≤ 2))

theorem result : Verdict 38 :=
  ⟨Twenty.blocked, Twenty.blocked_size, Twenty.blocked_packing.1,
   Twenty.blocked_packing.2, Twenty.blocked_last⟩

example : Verdict 38 := result

theorem next_size : ¬ Verdict 39 := by
  rintro ⟨C, n, six, small, stuck⟩
  obtain ⟨D, ⟨fresh, sizes, meets⟩, _⟩ := ReadShort.unique_row C n six small
  exact stuck D fresh ⟨sizes, meets⟩

theorem both : Verdict 38 ∧ ¬ Verdict 39 ∧ ReadShort.Verdict 39 ∧ ReadTwenty.Verdict false :=
  ⟨result, next_size, ReadShort.result, ReadTwenty.result⟩

end ReadSharp
