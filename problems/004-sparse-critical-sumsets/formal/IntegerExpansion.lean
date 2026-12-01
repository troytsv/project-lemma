import Basics
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.NAry
import Mathlib.Tactic

namespace SparseCritical

open Finset

private theorem two_translates (X : Finset ℤ) (hX : 5 ≤ X.card) (hap : APFree X)
    {a b : ℤ} (hab : a < b) :
    X.card + 3 ≤ (Finset.image₂ (· + ·) X {a,b}).card := by
  let D := X.filter (fun x => x + (b - a) ∈ X)
  let E := D.image (fun x => x + (b - a))
  have hD : D ⊆ X := Finset.filter_subset _ _
  have hE : E ⊆ X := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  have hdj : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro z hz hze
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hze
    have h := hap x (hD hx) z (hD hz) (z + (b-a)) (mem_filter.mp hz).2 (by omega)
    omega
  have hcE : E.card = D.card := card_image_of_injective _ (by
    intro i j hij
    dsimp at hij
    omega)
  have hsize := card_le_card (Finset.union_subset hD hE)
  rw [Finset.card_union_of_disjoint hdj, hcE] at hsize
  let U := X.image (fun x => x+a)
  let V := X.image (fun x => x+b)
  have hcU : U.card = X.card := card_image_of_injective _ (by
    intro i j hij
    dsimp at hij
    omega)
  have hcV : V.card = X.card := card_image_of_injective _ (by
    intro i j hij
    dsimp at hij
    omega)
  have hi : U ∩ V = D.image (fun x => x+b) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu, hv⟩ := mem_inter.mp hz
      obtain ⟨u, hu, hue⟩ := mem_image.mp hu
      obtain ⟨v, hv, hve⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, by
        have : v + (b-a) = u := by omega
        rw [this]
        exact hu⟩, hve⟩
    · intro hz
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      obtain ⟨hv, hd⟩ := mem_filter.mp hv
      exact mem_inter.mpr ⟨mem_image.mpr ⟨v + (b-a), hd, by omega⟩,
        mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hcI : (U ∩ V).card = D.card := by
    rw [hi, card_image_of_injective]
    intro i j hij
    dsimp at hij
    omega
  have hu : U ∪ V ⊆ Finset.image₂ (· + ·) X {a,b} := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      exact Finset.mem_image₂_of_mem hu (by simp)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      exact Finset.mem_image₂_of_mem hv (by simp)
  have hcu := card_le_card hu
  have hcalc := card_union_add_card_inter U V
  rw [hcU, hcV, hcI] at hcalc
  omega

private theorem many_translates (X : Finset ℤ) (hX : 5 ≤ X.card) (hap : APFree X)
    (Y : Finset ℤ) (hY : 2 ≤ Y.card) :
    X.card + Y.card + 1 ≤ (Finset.image₂ (· + ·) X Y).card := by
  induction Y using Finset.induction_on_max with
  | empty => simp at hY
  | insert a s hlt ih =>
    have han : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
    rw [card_insert_of_notMem han] at hY ⊢
    by_cases hs : 2 ≤ s.card
    · have hne : X.Nonempty := Finset.card_pos.mp (by omega)
      let x := X.max' hne
      have hx : x ∈ X := X.max'_mem hne
      have hnew : x + a ∉ Finset.image₂ (· + ·) X s := by
        intro hm
        obtain ⟨u, hu, v, hv, he⟩ := Finset.mem_image₂.mp hm
        have hux := X.le_max' u hu
        have hva := hlt v hv
        omega
      have hsubset : insert (x+a) (Finset.image₂ (· + ·) X s) ⊆
          Finset.image₂ (· + ·) X (insert a s) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact Finset.mem_image₂_of_mem hx (mem_insert_self _ _)
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.mp hz
          exact Finset.mem_image₂_of_mem hu (mem_insert_of_mem hv)
      have hc := card_le_card hsubset
      rw [card_insert_of_notMem hnew] at hc
      have hbound := ih hs
      omega
    · have hsingle : s.card = 1 := by omega
      obtain ⟨b, rfl⟩ := card_eq_one.mp hsingle
      have hba : b < a := hlt b (by simp)
      rw [show insert a ({b} : Finset ℤ) = {b,a} by ext; simp [or_comm]]
      have hbound := two_translates X hX hap hba
      omega

private def reflectionSlice (B C : Finset ℤ) : Finset ℤ :=
  Finset.image₂ (fun b c => b + b - c) B C

private theorem slice_membership (B C : Finset ℤ) (r : ℤ)
    (hC : ∀ c ∈ C, c % 2 = r) {z : ℤ} (hz : z ∈ reflectionSlice B C) :
    z % 2 = r := by
  obtain ⟨b, _, c, hc, rfl⟩ := Finset.mem_image₂.mp hz
  have := hC c hc
  omega

private theorem slice_bound (B C : Finset ℤ) (r : ℤ)
    (hC : ∀ c ∈ C, c % 2 = r) (hB : 5 ≤ B.card) (hap : APFree B)
    (hpos : 0 < C.card) :
    B.card + C.card - 1 ≤ (reflectionSlice B C).card ∧
      (2 ≤ C.card → B.card + C.card + 1 ≤ (reflectionSlice B C).card) := by
  let Y := C.image (fun c => -(c / 2))
  have hcY : Y.card = C.card := Finset.card_image_iff.mpr (by
    intro x hx y hy hxy
    change x ∈ C at hx
    change y ∈ C at hy
    dsimp at hxy
    have hxr := hC x hx
    have hyr := hC y hy
    omega)
  let S := Finset.image₂ (· + ·) B Y
  have hslice : reflectionSlice B C = S.image (fun z => 2*z-r) := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_image₂.mp hz
      have hcr := hC c hc
      exact mem_image.mpr ⟨b + -(c / 2),
        Finset.mem_image₂_of_mem hb (mem_image_of_mem _ hc), by omega⟩
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨b, hb, y, hy, rfl⟩ := Finset.mem_image₂.mp hw
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
      have hcr := hC c hc
      exact Finset.mem_image₂.mpr ⟨b, hb, c, hc, by omega⟩
  have hsc : (reflectionSlice B C).card = S.card := by
    rw [hslice, card_image_of_injective]
    intro i j hij
    dsimp at hij
    omega
  rw [hsc]
  have hstrong (hm : 2 ≤ C.card) : B.card + C.card + 1 ≤ S.card := by
    have hmany : B.card + Y.card + 1 ≤ S.card := many_translates B hB hap Y (by omega)
    omega
  refine ⟨?_, hstrong⟩
  by_cases hm : 2 ≤ C.card
  · have := hstrong hm
    omega
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have hin : B.image (fun b => b+y) ⊆ S := by
      intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
      exact Finset.mem_image₂_of_mem hb hy
    have hle := card_le_card hin
    rw [card_image_of_injective] at hle
    · omega
    · intro i j hij
      dsimp at hij
      omega

private theorem mixed_parity (B : Finset ℤ) (hB : 5 ≤ B.card) (hap : APFree B)
    (h0 : (B.filter (fun x => x % 2 = 0)).Nonempty)
    (h1 : (B.filter (fun x => x % 2 ≠ 0)).Nonempty) :
    3 * B.card ≤ (fullReflections B).card := by
  let C := B.filter (fun x => x % 2 = 0)
  let D := B.filter (fun x => x % 2 ≠ 0)
  have hc (c : ℤ) (hm : c ∈ C) : c % 2 = 0 := (mem_filter.mp hm).2
  have hd (d : ℤ) (hm : d ∈ D) : d % 2 = 1 := by
    have := (mem_filter.mp hm).2
    omega
  have hsum : C.card + D.card = B.card := Finset.card_filter_add_card_filter_not _
  have hpc : 0 < C.card := Finset.card_pos.mpr h0
  have hpd : 0 < D.card := Finset.card_pos.mpr h1
  obtain ⟨hC, hCm⟩ := slice_bound B C 0 hc hB hap hpc
  obtain ⟨hD, hDm⟩ := slice_bound B D 1 hd hB hap hpd
  have hdj : Disjoint (reflectionSlice B C) (reflectionSlice B D) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have := slice_membership B C 0 hc hz
    have := slice_membership B D 1 hd hw
    omega
  have hin : reflectionSlice B C ∪ reflectionSlice B D ⊆ fullReflections B := by
    intro z hz
    have hx : z ∈ reflectionSlice B B := by
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_image₂.mp hz
        exact Finset.mem_image₂_of_mem hb (mem_filter.mp hc).1
      · obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_image₂.mp hz
        exact Finset.mem_image₂_of_mem hb (mem_filter.mp hd).1
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_image₂.mp hx
    exact mem_biUnion.mpr ⟨b, hb, mem_image_of_mem _ hc⟩
  have htotal := card_le_card hin
  rw [card_union_of_disjoint hdj] at htotal
  by_cases h : 2 ≤ C.card
  · have := hCm h
    omega
  · have := hDm (by omega)
    omega

private theorem interval_expansion (n : ℕ) (B : Finset ℤ) (hB : 5 ≤ B.card)
    (hap : APFree B) (hbnd : ∀ b ∈ B, -(n : ℤ) ≤ b ∧ b ≤ (n : ℤ)) :
    3 * B.card ≤ (fullReflections B).card := by
  induction n using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hm : (B.filter (fun x => x % 2 = 0)).Nonempty ∧
        (B.filter (fun x => x % 2 ≠ 0)).Nonempty
    · exact mixed_parity B hB hap hm.1 hm.2
    have hs : ∃ r : ℤ, ∀ x ∈ B, x % 2 = r := by
      by_cases h0 : (B.filter (fun x => x % 2 = 0)).Nonempty
      · refine ⟨0, fun x hx => ?_⟩
        by_contra hxr
        exact hm ⟨h0, ⟨x, mem_filter.mpr ⟨hx, hxr⟩⟩⟩
      · refine ⟨1, fun x hx => ?_⟩
        by_cases hxr : x % 2 = 0
        · exact (h0 ⟨x, mem_filter.mpr ⟨hx, hxr⟩⟩).elim
        · omega
    obtain ⟨r, hr⟩ := hs
    have hn : 2 ≤ n := by
      by_contra h
      have hsub : B ⊆ ({-1, 0, 1} : Finset ℤ) := by
        intro b hb
        obtain ⟨hlo, hhi⟩ := hbnd b hb
        have he : b = -1 ∨ b = 0 ∨ b = 1 := by omega
        rcases he with rfl | rfl | rfl <;> simp
      have hle := card_le_card hsub
      norm_num at hle
      omega
    let I := B.image (fun x => x / 2)
    have hiB : I.card = B.card := card_image_iff.mpr (by
      intro x hx y hy hxy
      change x ∈ B at hx
      change y ∈ B at hy
      dsimp at hxy
      have hx' := hr x hx
      have hy' := hr y hy
      omega)
    have hiAP : APFree I := by
      intro x hx y hy z hz hxyz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      have ha' := hr a ha
      have hb' := hr b hb
      have hc' := hr c hc
      have hab := hap a ha b hb c hc (by omega)
      rw [hab]
    have hiBound : ∀ x ∈ I, -((n-1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n-1 : ℕ) : ℤ) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨hlo, hhi⟩ := hbnd b hb
      omega
    have hres := ih (n-1) (by omega) I (by omega) hiAP hiBound
    have hsub : (fullReflections I).image (fun x => 2*x+r) ⊆ fullReflections B := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, hw⟩ := mem_biUnion.mp hw
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      have ha' := hr a ha
      have hd' := hr d hd
      exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨d, hd, by omega⟩⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective] at hle
    · omega
    · intro i j hij
      dsimp at hij
      omega

theorem integer_expansion (B : Finset ℤ) (hcard : 5 ≤ B.card) (hap : APFree B) :
    3 * B.card ≤ (fullReflections B).card := by
  have hb : B.Nonempty := Finset.card_pos.mp (by omega)
  let n := max (B.min' hb).natAbs (B.max' hb).natAbs
  apply interval_expansion n B hcard hap
  intro b hm
  have hlo := B.min'_le b hm
  have hhi := B.le_max' b hm
  have h0 : (B.min' hb).natAbs ≤ n := le_max_left _ _
  have h1 : (B.max' hb).natAbs ≤ n := le_max_right _ _
  omega

end SparseCritical