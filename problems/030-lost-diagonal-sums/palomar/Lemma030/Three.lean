module

public import Lemma030.Narrow

@[expose] public section

/-! Three centres. In coordinates {0,1,3} the five off-diagonal outputs
cannot contain the translate of the negative triple forced by a missing sum. -/
namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

private def I : Finset ℤ := {0,1,3}
private def M : Finset ℤ := {-3,-1,2,5,6}

private lemma table :
    M.card = 5 ∧ M ⊆ values I ∧ Disjoint M I ∧
    (∀ x ∈ M, -3 ≤ x ∧ x ≤ 6) ∧ (∀ x ∈ I, 0 ≤ x ∧ x ≤ 3) ∧
    (∀ x ∈ M, ∃ a ∈ I, x-a ∉ M ∧ -4 ≤ x-a ∧ x-a ≤ 6) := by decide +kernel

private lemma small_inj (hp : 11 ≤ p) {x y : ℤ} (hx : -4 ≤ x ∧ x ≤ 6)
    (hy : -4 ≤ y ∧ y ≤ 6) (he : (x : ZMod p) = y) : x = y := by
  have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega))).symm

lemma three_wall (hp : 11 ≤ p) :
    5 ≤ (off (base p)).card ∧ ∀ m : ZMod p, 6 ≤ (wall (base p) m).card := by
  obtain ⟨h5,hv,hd,hM,hI,hh⟩ := table
  let f : ℤ → ZMod p := Int.cast
  have hi : I.image f = base p := by simp [I, f, base, image_insert]
  have hs : M.image f ⊆ off (base p) := by
    intro x hx
    obtain ⟨i,he,rfl⟩ := mem_image.mp hx
    rw [← hi]
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp (hv he)
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact mem_image.mpr ⟨(f a,f b),mem_product.mpr ⟨mem_image_of_mem _ ha,
        mem_image_of_mem _ hb⟩,by simp [f]⟩
    · intro hj
      obtain ⟨j,hj',heq⟩ := mem_image.mp hj
      have := hI j hj'
      have := hM i he
      have e := small_inj hp (x := j) (y := i) (by omega) (by omega) heq
      exact disjoint_left.mp hd he (e ▸ hj')
  have hc : (M.image f).card = 5 := by
    rw [card_image_of_injOn,h5]
    intro i hi' j hj he
    have := hM i hi'
    have := hM j hj
    exact small_inj hp (by omega) (by omega) he
  refine ⟨by rw [← hc]; exact card_le_card hs,?_⟩
  intro m
  have hw : M.image f ⊆ wall (base p) m := hs.trans subset_union_left
  suffices ∃ x ∈ wall (base p) m, x ∉ M.image f by
    obtain ⟨x,hx,hn⟩ := this
    have := card_le_card (insert_subset hx hw)
    rw [card_insert_of_notMem hn,hc] at this
    exact this
  have ht (a : ZMod p) (ha : a ∈ base p) : m-a ∈ wall (base p) m :=
    mem_union_right _ (mem_image_of_mem (fun x => m-x) ha)
  by_cases he : m ∈ M.image f
  · obtain ⟨i,hi',rfl⟩ := mem_image.mp he
    obtain ⟨a,ha,hn,hl,hu⟩ := hh i hi'
    refine ⟨f i - f a,ht _ (hi ▸ mem_image_of_mem f ha),?_⟩
    intro hy
    obtain ⟨j,hj,heq⟩ := mem_image.mp hy
    have := hM j hj
    have ha' : f j = ((i-a : ℤ) : ZMod p) := by simpa [f] using heq
    exact hn ((small_inj hp (x := j) (y := i-a) (by omega) (by omega) ha') ▸ hj)
  · exact ⟨m,by simpa using ht 0 (by simp [base]),he⟩

lemma low_three (h : Free B) (hp : 5 ≤ p) (hn : B.card = 3)
    (hl : (off B).card < 2*B.card) : Similar B (base p) := by
  obtain ⟨d,hd,hr,hr'⟩ := low_edge h hn.ge hl
  obtain ⟨C,hs,h0,h1,h3,_⟩ := through_three h (double_prime (by omega)) hd (by omega)
  have he : base p = C := by
    apply eq_of_subset_of_card_le (base_sub h0 h1 h3)
    obtain ⟨a,u,hu,rfl⟩ := hs
    rw [copy_card _ _ hu,hn,base_size (by omega)]
  exact he.symm ▸ hs

lemma narrow_three (h : Narrow A B) (hp : 11 ≤ p) (hn : B.card = 3) : False := by
  obtain ⟨X,hx⟩ := h.transfer (low_three h.free (by omega) hn h.cut)
  obtain ⟨m,_,hm⟩ := hx.missing
  have := (three_wall hp).2 m
  rw [base_size (by omega)] at hm
  omega

end Reflection
