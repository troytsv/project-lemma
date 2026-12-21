import EdgeBase

/-! The nine-pair budget at score 38. Restricting the target pairs inside
an independent three- or four-set makes room for two or three marks. -/
namespace Edge38
open Seven Finset Reflection019 Balanced28

def Split (A : Finset ℤ) := ∃ E ⊆ A, Colour A E ∧ E.card = 3

def excluded (A S : Finset ℤ) := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ S, ∀ d ∈ S,
  2*a-c = 2*b-d → c = d

def same (E F : Finset ℤ) := E.powersetCard 2 ∪ F.powersetCard 2

private theorem same_card {E F : Finset ℤ} (d : Disjoint E F) :
    (same E F).card = E.card.choose 2 + F.card.choose 2 := by
  have dis : Disjoint (E.powersetCard 2) (F.powersetCard 2) := by
    rw [disjoint_left] at d ⊢
    intro x hx hy
    obtain ⟨e,n⟩ := mem_powersetCard.mp hx
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<x.card by omega)
    exact d (e hz) ((mem_powersetCard.mp hy).1 hz)
  rw [same,card_union_of_disjoint dis,card_powersetCard,card_powersetCard]

private theorem room {A E S : Finset ℤ} (n : A.card=7)
    (hs : S ⊆ A) (he : E ⊆ A) (ne : E.card=3) {k : ℕ} (ok : k≤1 ∨ k+1≤S.card) :
    (same E (A \ E) \ same (S ∩ E) (S \ E)).card + k ≤ 10 := by
  have sub : same (S ∩ E) (S \ E) ⊆ same E (A \ E) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨t,r⟩ := mem_powersetCard.mp h
      exact mem_union_left _ (mem_powersetCard.mpr ⟨t.trans inter_subset_right,r⟩)
    · obtain ⟨t,r⟩ := mem_powersetCard.mp h
      refine mem_union_right _ (mem_powersetCard.mpr ⟨t.trans ?_,r⟩)
      intro y hy
      obtain ⟨u,v⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hs u,v⟩
  have d : Disjoint (S ∩ E) (S \ E) := by
    rw [disjoint_left]
    exact fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2
  have ds : Disjoint E (A \ E) := by
    rw [disjoint_left]
    exact fun _ a b => (mem_sdiff.mp b).2 a
  rw [card_sdiff_of_subset sub,same_card d,same_card ds,card_sdiff_of_subset he,n,ne]
  have tiny (j : ℕ) (h : j≤7) : j ≤ j.choose 2 + 1 := by
    interval_cases j <;> decide
  have sa := card_le_card hs
  have a := card_inter_add_card_sdiff S E
  have h := tiny (S ∩ E).card (by omega)
  have h' := tiny (S \ E).card (by omega)
  rw [show Nat.choose 3 2 + Nat.choose (7-3) 2 = 9 by decide]
  omega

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

theorem unmarked {A : Finset ℤ} (bad : Threat A) (hp : Split A)
    {S : Finset ℤ} (hs : S ⊆ A) (fresh : excluded A S) (D : Finset Comparison)
    (size : D.card≤1 ∨ D.card+1≤S.card) :
    ∃ a b x y c d, Fork A a b x y c d ∧ mark a b c d ∉ D ∧ mark x y c d ∉ D := by
  obtain ⟨E,sub,colour,se⟩ := hp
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
  let T := same E (A \ E) \ same (S ∩ E) (S \ E)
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
    have out : target q ∉ same (S ∩ E) (S \ E) := by
      intro h
      have inside : target q ⊆ S := by
        rcases mem_union.mp h with h|h
        · exact (mem_powersetCard.mp h).1.trans inter_subset_left
        · exact (mem_powersetCard.mp h).1.trans sdiff_subset
      exact hne (fresh _ ha _ hb _ (inside (by simp [target])) _ (inside (by simp [target])) he)
    refine mem_sdiff.mpr ⟨mem_union.mpr ?_,out⟩
    by_cases h : q.2 ∈ E
    · exact Or.inl (mem_powersetCard.mpr ⟨insert_subset h (singleton_subset_iff.mpr (hh.mp h)),
        card_pair hne⟩)
    · exact Or.inr (mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨hc,h⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hd,mt hh.mpr h⟩)), card_pair hne⟩)
  have lt : T.card + D.card < extras.card := by
    have hsub : R.image rep ⊆ P := by
      intro q hq
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact (hr _ hw).1
    have hT : T.card+D.card ≤ 10 := room bad.n hs sub se size
    have hi : (R.image rep).card ≤ (reflections A).card := card_image_le
    have hp : P.card = A.card*A.card := card_product _ _
    unfold extras
    have capacity := bad.hit
    unfold score at capacity
    have := bad.n
    rw [card_sdiff_of_subset hsub,hp,bad.n]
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

end Edge38
