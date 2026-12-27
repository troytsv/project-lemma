module

public import Lemma038.AbelianArms
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Counting the distinct sums without ordering the rows

Give each incidence weight one, and each private incidence one more.
In a dense family each row has weight four and each sum weight two.
-/
namespace AbelianTriple
open Finset

variable {G : Type*} [AddCommGroup G]

abbrev label (p : G × G) := p.1 + p.2
abbrev sums [DecidableEq G] (S T : Finset G) := (S ×ˢ T).image label

namespace Rows
variable {S T : Finset G}

open scoped Classical in
noncomputable def privateGrid (S T : Finset G) :=
  (S ×ˢ T).filter fun p => ¬ Shared S T p.1 p.2

lemma mem_private {p : G × G} :
    p ∈ privateGrid S T ↔ p ∈ S ×ˢ T ∧ ¬ Shared S T p.1 p.2 := by
  classical
  exact mem_filter

lemma private_card (ap : Free S) (f : Free T) (n : T.card=3) (d : Dense S T) :
    (privateGrid S T).card = S.card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · exact fun _ hp => (mem_product.mp (mem_private.mp hp).1).1
  · rintro ⟨x,i⟩ hi ⟨y,j⟩ hj h
    change x = y at h
    subst y
    obtain ⟨ui,pi⟩ := mem_private.mp hi
    obtain ⟨uj,pj⟩ := mem_private.mp hj
    exact Prod.ext rfl (private_unique n d (mem_product.mp ui).1
      (mem_product.mp ui).2 (mem_product.mp uj).2 pi pj)
  · intro x hx
    obtain ⟨i,hi,pi⟩ := private_entry ap f n d hx
    exact ⟨(x,i),mem_private.mpr ⟨mem_product.mpr ⟨hx,hi⟩,pi⟩,rfl⟩

lemma col_ne {p q : G × G} (e : label p = label q) (ne : p ≠ q) : p.2 ≠ q.2 := by
  intro h
  unfold label at e
  rw [h] at e
  exact ne (Prod.ext (add_right_cancel e) h)

lemma unique_entry {p : G × G} (S T : Finset G) :
    ¬ Shared S T p.1 p.2 ↔ ∀ q ∈ S ×ˢ T, label p = label q → p = q := by
  constructor
  · intro h q hq e
    obtain ⟨x,j⟩ := mem_product.mp hq
    by_contra ne
    exact h ⟨q.2,j,(col_ne e ne).symm,by rwa [offset e]⟩
  · rintro h ⟨j,hj,ne,hx⟩
    apply ne
    exact congrArg Prod.snd (h (p.1 + (p.2-j),j) (mem_product.mpr ⟨hx,hj⟩)
      (by simp only [label]; abel)).symm

variable [DecidableEq G]

lemma at_most_two (ap : Free S) (n : T.card=3) (d : Dense S T) (z : G) :
    ((S ×ˢ T).filter fun p => label p = z).card ≤ 2 := by
  by_contra! bad
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := two_lt_card.mp bad
  obtain ⟨pu,ep⟩ := mem_filter.mp hp
  obtain ⟨qu,eq⟩ := mem_filter.mp hq
  obtain ⟨ru,er⟩ := mem_filter.mp hr
  obtain ⟨hx,ha⟩ := mem_product.mp pu
  obtain ⟨hy,hb⟩ := mem_product.mp qu
  obtain ⟨hz,hc⟩ := mem_product.mp ru
  have e := ep.trans eq.symm
  have e' := ep.trans er.symm
  exact no_three ap d (frame n ha hb hc (col_ne e pq) (col_ne e' pr)
    (col_ne (eq.trans er.symm) qr)) hx hy hz e e'

lemma weight (ap : Free S) (n : T.card=3) (d : Dense S T) {z : G} (hz : z ∈ sums S T) :
    ((S ×ˢ T).filter fun p => label p = z).card +
      ((privateGrid S T).filter fun p => label p = z).card = 2 := by
  let A := (S ×ˢ T).filter fun p => label p = z
  let B := (privateGrid S T).filter fun p => label p = z
  have mem (p : G × G) : p ∈ B ↔ p ∈ A ∧ ∀ q ∈ A, p = q := by
    constructor
    · intro h
      obtain ⟨g,e⟩ := mem_filter.mp h
      obtain ⟨hp,priv⟩ := mem_private.mp g
      refine ⟨mem_filter.mpr ⟨hp,e⟩,?_⟩
      intro q hq
      obtain ⟨u,v⟩ := mem_filter.mp hq
      exact (unique_entry S T).mp priv q u (e.trans v.symm)
    · rintro ⟨h,one⟩
      obtain ⟨hp,e⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_private.mpr ⟨hp,(unique_entry S T).mpr ?_⟩,e⟩
      exact fun q u v => one q (mem_filter.mpr ⟨u,v.symm.trans e⟩)
  obtain ⟨p,hp,e⟩ := mem_image.mp hz
  have lo : 0 < A.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
  have hi : A.card ≤ 2 := at_most_two ap n d _
  change A.card + B.card = 2
  by_cases h : A.card ≤ 1
  · have same : B = A := by
      ext q
      exact (mem q).trans ⟨And.left,fun hq => ⟨hq,card_le_one.mp h q hq⟩⟩
    rw [same]
    omega
  · have empty : B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      have u := ((mem r).mp hr).2
      exact h (card_le_one.mpr fun i hi j hj => (u i hi).symm.trans (u j hj))
    rw [empty,card_empty]
    omega

theorem dense_count (ap : Free S) (f : Free T) (n : T.card=3) (d : Dense S T) :
    (sums S T).card = 2*S.card := by
  have a := card_eq_sum_card_image label (S ×ˢ T)
  have b := card_eq_sum_card_fiberwise (s := privateGrid S T) (f := label) (t := sums S T)
    (fun p hp => mem_image_of_mem _ (mem_private.mp hp).1)
  have tot : (S ×ˢ T).card + (privateGrid S T).card = (sums S T).card * 2 := by
    rw [a,b,← sum_add_distrib]
    calc
      _ = ∑ _z ∈ sums S T, 2 := sum_congr rfl fun _ hz => weight ap n d hz
      _ = _ := by simp
  rw [private_card ap f n d,card_product,n] at tot
  omega

end Rows
end AbelianTriple
