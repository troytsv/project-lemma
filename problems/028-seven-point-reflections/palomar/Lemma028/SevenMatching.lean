module

public import Lemma028.SevenColumns

@[expose] public section

namespace Seven
open Finset Reflection019

def ThinShape (B : Finset ℤ) (u v d : ℤ) : Prop :=
  (∃ a b w : ℤ, B={a,a+d,b,b+d,w}) ∨ (∃ x y w : ℤ, B={u-d,v+d,x,y,w})

/-- The two source pairs are either in the five-element class or meet
opposite ends of the minority pair. Both contacts have to be retained. -/
theorem matching {A : Finset ℤ} {u v d : ℤ} (bad : Bad A)
    (hu : u ∈ A) (hv : v ∈ A) (uv : u ≠ v) (equ : v=u+2*d) (syn : Sync A {u,v})
    (many : 2 ≤ (arrows A d).card) :
    (arrows A d).card = 2 ∧ ThinShape (A \ {u,v}) u v d := by
  let J := arrows A d
  let B := A \ {u,v}
  have size : B.card=5 := by
    have sub : ({u,v} : Finset ℤ) ⊆ A := insert_subset hu (singleton_subset_iff.mpr hv)
    unfold B
    rw [card_sdiff_of_subset sub,bad.n,card_pair uv]
  have info (x : ℤ) (hx : x ∈ J) : x ∈ A ∧ x+d ∈ A ∧ x ≠ u ∧ x+d ≠ v := by
    obtain ⟨hx,hxd⟩ := mem_filter.mp hx
    have mid (z : ℤ) (hz : z ∈ A) : z≠u+d := by
      intro e
      have := bad.ap u hu z hz v hv (by omega)
      omega
    exact ⟨hx,hxd,fun eq => mid _ hxd (by omega),fun eq => mid _ hx (by omega)⟩
  have low : 2 ≤ J.card := many
  by_cases same : ∃ x ∈ J, x ≠ v ∧ x+d ≠ u
  · obtain ⟨a,ha,av,adu⟩ := same
    obtain ⟨ha0,had,au,adv⟩ := info _ ha
    have first (x : ℤ) (hx : x ∈ J) : x ∈ B ∧ x+d ∈ B := by
      obtain ⟨hx0,hxd,xu,xdv⟩ := info _ hx
      have iff := (syn a ha0 (a+d) had x hx0 (x+d) hxd (by omega)).mp
        (by simp [au,av,adu,adv])
      have eqs : x=v ↔ x+d=u := by simpa [xu,xdv] using iff
      have xv : x ≠ v := by
        intro eq
        have := eqs.mp eq
        omega
      exact ⟨mem_sdiff.mpr ⟨hx0,by simp [xu,xv]⟩,
        mem_sdiff.mpr ⟨hxd,by simp [xdv,mt eqs.mpr xv]⟩⟩
    let K := J.image (fun a => a+d)
    have dis : Disjoint J K := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
      have := bad.ap _ (info y hy).1 _ (info y hy).2.1 _ (info _ hx).2.1 (by omega)
      omega
    have sub : J ∪ K ⊆ B := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (first x h).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact (first y hy).2
    have count : (J ∪ K).card=J.card+J.card := by
      rw [card_union_of_disjoint dis]
      have hi : Function.Injective (fun a : ℤ => a+d) := fun _ _ e => add_right_cancel e
      rw [show K = J.image (fun a => a+d) by rfl,card_image_of_injective _ hi]
    have le := card_le_card sub
    have two : J.card=2 := by omega
    have rest : (B \ (J ∪ K)).card=1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨w,hw⟩ := card_eq_one.mp rest
    obtain ⟨i,j,_,he⟩ := card_eq_two.mp two
    refine ⟨two,Or.inl ⟨i,j,w,?_⟩⟩
    change B = _
    have fill := sdiff_union_of_subset sub
    rw [hw,show K=J.image (fun a => a+d) by rfl,he] at fill
    rw [← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union,mem_image]
    grind
  · push Not at same
    have sub : J ⊆ {v,u-d} := by
      intro x hx
      by_cases e : x=v
      · simp [e]
      · have := same x hx e
        simp [show x=u-d by omega]
    have hcount : ({v,u-d} : Finset ℤ).card=2 := card_pair (by omega)
    have eq : J = {v,u-d} := eq_of_subset_of_card_le sub (hcount ▸ low)
    have hv' : v ∈ J := eq.symm ▸ (by simp : v ∈ ({v,u-d} : Finset ℤ))
    have hu' : u-d ∈ J := eq.symm ▸ (by simp : u-d ∈ ({v,u-d} : Finset ℤ))
    have out : ({u-d,v+d} : Finset ℤ) ⊆ B := by
      apply insert_subset
      · exact mem_sdiff.mpr ⟨(info _ hu').1,by simp only [mem_insert,mem_singleton]; omega⟩
      · exact singleton_subset_iff.mpr (mem_sdiff.mpr
          ⟨(info _ hv').2.1,by simp only [mem_insert,mem_singleton]; omega⟩)
    have rest : (B \ {u-d,v+d}).card=3 := by
      rw [card_sdiff_of_subset out,card_pair (by omega),size]
    obtain ⟨x,y,w,_,_,_,hw⟩ := card_eq_three.mp rest
    have fill := sdiff_union_of_subset out
    rw [hw] at fill
    refine ⟨by change J.card=2; rwa [eq],Or.inr ⟨x,y,w,?_⟩⟩
    change B = _
    rw [← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto

theorem two_class {A : Finset ℤ} {u v : ℤ} (bad : Bad A) (no : ¬Drop A)
    (hu : u ∈ A) (hv : v ∈ A) (uv : u≠v) (col : Colour A {u,v}) (syn : Sync A {u,v}) :
    Full A u v ∧ Full A v u ∧ ∃ d, v = u+2*d ∧ ThinShape (A \ {u,v}) u v d := by
  obtain ⟨le,first⟩ := columns bad no hu hv col
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (column A u ∩ column A v).card by omega)
  obtain ⟨a,_,ha⟩ := mem_image.mp (mem_inter.mp hw).1
  obtain ⟨b,_,hb⟩ := mem_image.mp (mem_inter.mp hw).2
  have eq : v = u+2*(b-a) := by omega
  rw [intersection eq] at le
  obtain ⟨size,shape⟩ := matching bad hu hv uv eq syn le
  have bound : (column A u ∩ column A v).card ≤ 2 := (intersection eq).trans_le size.le
  have col' : Colour A {v,u} := by rw [pair_comm]; exact col
  exact ⟨first bound,(columns bad no hv hu col').2 (by rw [inter_comm]; exact bound),_,eq,shape⟩

end Seven
