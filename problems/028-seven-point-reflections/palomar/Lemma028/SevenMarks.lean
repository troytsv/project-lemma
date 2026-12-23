module

public import Lemma028.SevenBase
public import Lemma028.Targets

@[expose] public section

/-! For each reflection, compare the remaining representations with a chosen one.
Up to three specified comparisons can be set aside. -/
namespace Seven
open Finset Reflection019 Balanced28

abbrev Comparison := Finset (ℤ × ℤ)
def mark (a b c d : ℤ) : Comparison := {(a,c),(b,d)}

theorem mark_rev (a b c d : ℤ) : mark b a d c = mark a b c d := by
  simp only [mark,pair_comm (b,d) (a,c)]

private theorem align_pair {α : Type} [DecidableEq α] {a b c d : α} (hne : c ≠ d) (h : ({a,b} : Finset α) = {c,d}) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc : c ∈ ({c,d} : Finset α) := by simp
  have hd : d ∈ ({c,d} : Finset α) := by simp
  rw [← h, mem_insert, mem_singleton] at hc hd
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact (hne (hc.trans hd.symm)).elim
  · exact Or.inl ⟨hc, hd⟩
  · exact Or.inr ⟨hc, hd⟩
  · exact (hne (hc.trans hd.symm)).elim

private def value (q : ℤ × ℤ) := 2*q.1-q.2

theorem demand {A : Finset ℤ} (hp : Pressure A) (D : Finset Comparison) (size : D.card ≤ 3) :
    ∃ a b x y c d, Fork A a b x y c d ∧ mark a b c d ∉ D ∧ mark x y c d ∉ D := by
  obtain ⟨E,sub,colour,capacity⟩ := hp
  classical
  let P := A ×ˢ A
  let R := P.image value
  have pre (w : ℤ) : ∃ q : ℤ × ℤ, w ∈ R → q ∈ P ∧ value q = w := by
    by_cases hw : w ∈ R
    · obtain ⟨q,hq,he⟩ := mem_image.mp hw
      exact ⟨q,fun _ => ⟨hq,he⟩⟩
    · exact ⟨(0,0),fun h => (hw h).elim⟩
  choose rep hr using pre
  let extras := P \ R.image rep
  let mate := fun q => rep (value q)
  let target := fun q => ({q.2,(mate q).2} : Finset ℤ)
  let T := E.powersetCard 2 ∪ (A \ E).powersetCard 2
  have info (q) (hq : q ∈ extras) :
      q.1 ∈ A ∧ q.2 ∈ A ∧ (mate q).1 ∈ A ∧ (mate q).2 ∈ A ∧
      q.2 ≠ (mate q).2 ∧ value q = value (mate q) := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hq
    have hv : value q ∈ R := mem_image_of_mem value hp
    have hw : mate q ∈ P ∧ value (mate q) = value q := hr _ hv
    refine ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,
      (mem_product.mp hw.1).1,(mem_product.mp hw.1).2,?_,hw.2.symm⟩
    intro h
    have he := hw.2
    unfold value at he
    exact hn (mem_image.mpr ⟨_,hv,Prod.ext (by change (mate q).1 = q.1; omega) h.symm⟩)
  have maps : Set.MapsTo target extras T := by
    intro q hq
    obtain ⟨ha,hc,hb,hd,hne,he⟩ := info q hq
    have hh := colour _ ha _ hb _ hc _ hd he
    apply mem_union.mpr
    by_cases h : q.2 ∈ E
    · exact Or.inl (mem_powersetCard.mpr ⟨insert_subset h (singleton_subset_iff.mpr (hh.mp h)),
        card_pair hne⟩)
    · exact Or.inr (mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨hc,h⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hd,mt hh.mpr h⟩)), card_pair hne⟩)
  have lt : T.card + 3 < extras.card := by
    have hsub : R.image rep ⊆ P := by
      intro q hq
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact (hr _ hw).1
    have hT := card_union_le (E.powersetCard 2) ((A \ E).powersetCard 2)
    rw [card_powersetCard,card_powersetCard,card_sdiff_of_subset sub] at hT
    have hi : (R.image rep).card ≤ (reflections A).card := card_image_le
    have hp : P.card = A.card*A.card := card_product _ _
    unfold T extras
    unfold score at capacity
    rw [card_sdiff_of_subset hsub,hp]
    omega
  let key := fun q => ({q,mate q} : Comparison)
  let banned := extras.filter (fun q => key q ∈ D)
  have few : banned.card ≤ D.card := by
    apply card_le_card_of_injOn (f:=key)
    · exact fun _ h => (mem_filter.mp h).2
    · intro q hq s hs eq
      have hqm : q ∉ R.image rep := (mem_sdiff.mp (mem_filter.mp hq).1).2
      have sm : mate s ∈ R.image rep :=
        mem_image_of_mem rep (mem_image_of_mem value
          (mem_sdiff.mp (mem_filter.mp hs).1).1)
      have m : q ∈ key s := eq ▸ (show q ∈ key q by simp [key])
      simp only [key,mem_insert,mem_singleton] at m
      exact m.resolve_right (fun he => hqm (he.symm ▸ sm))
  have subb : banned ⊆ extras := filter_subset _ _
  have short : T.card < (extras \ banned).card := by
    rw [card_sdiff_of_subset subb]
    omega
  have maps' : Set.MapsTo target (↑(extras \ banned)) (↑T) := by
    intro q h
    exact maps (mem_sdiff.mp h).1
  obtain ⟨q,hq',s,hs',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to short maps'
  obtain ⟨hq,nq⟩ := mem_sdiff.mp hq'
  obtain ⟨hs,ns⟩ := mem_sdiff.mp hs'
  have notq : key q ∉ D := fun ht => nq (mem_filter.mpr ⟨hq,ht⟩)
  have nots : key s ∉ D := fun ht => ns (mem_filter.mpr ⟨hs,ht⟩)
  obtain ⟨ha,hc,hb,hd,hcd,hqv⟩ := info q hq
  obtain ⟨hu,hx,hv,hy,hxy,hsv⟩ := info s hs
  have out : value q ≠ value s := by
    intro hvv
    have same : mate q = mate s := congrArg rep hvv
    have h : q.2 ∈ target s := he ▸ (show q.2 ∈ target q by simp [target])
    rw [show target s = {s.2,(mate s).2} from rfl,mem_insert,mem_singleton,← same] at h
    have h2 := h.resolve_right hcd
    unfold value at hvv
    exact hne (Prod.ext (by omega) h2)
  unfold value at hqv hsv out
  rcases align_pair hxy he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · refine ⟨_,_,_,_,_,_,⟨ha,hb,hu,hv,hc,hd,hcd,by omega,hqv,by omega⟩,notq,?_⟩
    rw [← h1,← h2]
    exact nots
  · refine ⟨_,_,_,_,_,_,⟨ha,hb,hv,hu,hc,hd,hcd,by omega,hqv,by omega⟩,notq,?_⟩
    rw [← h2,← h1,mark_rev]
    exact nots

end Seven
