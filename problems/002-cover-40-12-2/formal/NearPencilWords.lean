import PencilWordFamily
import ForkPressure

namespace CoverForty.PencilRows
open Finset Incidence

private theorem word_overlap (w v : Word) :
    (wordRow w ∩ wordRow v).card = (univ.filter fun j => w j = v j).card := by
  let f (j : Fin 4) := petal j (w j)
  have inj : Function.Injective f := fun j k h =>
    congrArg Prod.fst (@petal_inj (j,w j) (k,w k) h)
  have eq : wordRow w ∩ wordRow v = (univ.filter fun j => w j = v j).image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨hw,hv⟩ := mem_inter.mp hp
      obtain ⟨j,_,hj⟩ := mem_image.mp hw
      obtain ⟨k,_,hk⟩ := mem_image.mp hv
      have h := @petal_inj (j,w j) (k,v k) (hj.trans hk.symm)
      obtain rfl : j = k := congrArg Prod.fst h
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd h⟩,hj⟩
    · intro hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      have h := (mem_filter.mp hj).2
      refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j),?_⟩
      change petal j (w j) ∈ wordRow v
      rw [h]
      exact mem_image_of_mem (fun k => petal k (v k)) (mem_univ j)
  rw [eq,card_image_of_injective _ inj]

private theorem word_triple_partners {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {w v u : Word} (hw : w ∈ lowWords B) (hv : v ∈ lowWords B) (hu : u ∈ lowWords B)
    (h : (univ.filter fun j => w j = v j).card = 3)
    (g : (univ.filter fun j => w j = u j).card = 3) : v = u := by
  obtain ⟨x,hx,rx⟩ := word_mem.mp hw
  obtain ⟨y,hy,ry⟩ := word_mem.mp hv
  obtain ⟨z,hz,rz⟩ := word_mem.mp hu
  have hit (a : Point) (t : Word) (r : row B a = wordRow t) :
      hits B x a = (univ.filter fun j => w j = t j).card := by
    rw [hits,rx,r,word_overlap]
  exact wordRow_inj (ry.symm.trans ((triple_partners_equal full cov
    (mem_filter.mp (mem_sdiff.mp hx).1).2 (mem_filter.mp (mem_sdiff.mp hy).1).2
    (mem_filter.mp (mem_sdiff.mp hz).1).2 ((hit y v ry).trans h) ((hit z u rz).trans g)).trans rz))

/-- Three rays with at most two symbols each support at most eight low words. -/
theorem three_thin_bound {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) (thin : Finset (Fin 4))
    (size : 3 ≤ thin.card)
    (allowed : ∀ k ∈ thin, ∃ a b : Fin 3, ∀ w ∈ lowWords B, w k = a ∨ w k = b) :
    (lowWords B).card ≤ 8 := by
  classical
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp size
  obtain ⟨a, a', ha⟩ := allowed i hi
  obtain ⟨b, b', hb⟩ := allowed j hj
  obtain ⟨c, c', hc⟩ := allowed k hk
  let S : Finset (Fin 4) := {i,j,k}
  have hS : S.card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  have rest : (univ \ S).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hS]
  obtain ⟨l,hl⟩ := card_eq_one.mp rest
  have outside (p : Fin 4) (h : p ∉ S) : p = l :=
    mem_singleton.mp (hl ▸ mem_sdiff.mpr ⟨mem_univ p,h⟩)
  let bit (w : Word) (p : Fin 4) (s : Fin 3) := decide (w p = s)
  let group (w : Word) : Bool × Bool :=
    (bit w i a == bit w j b,bit w i a == bit w k c)
  have bit_eq (w v : Word) (p : Fin 4) (s t : Fin 3)
      (hw : w p = s ∨ w p = t) (hv : v p = s ∨ v p = t) :
      bit w p s = bit v p s ↔ w p = v p := by
    constructor
    · intro e
      rcases hw with h | h <;> rcases hv with g | g <;> simp_all [bit]
    · intro e
      simp [bit,e]
  have bit_relation (a₀ a₁ b₀ b₁ : Bool) (e : (a₀ == b₀) = (a₁ == b₁)) :
      (a₀ = a₁ ↔ b₀ = b₁) := by
    cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> simp_all
  have same (w v : Word) (hw : w ∈ lowWords B) (hv : v ∈ lowWords B)
      (e : group w = group v) :
      ∀ p ∈ S, w i = v i ↔ w p = v p := by
    have ej := bit_relation _ _ _ _ (congrArg Prod.fst e)
    have ek := bit_relation _ _ _ _ (congrArg Prod.snd e)
    rw [bit_eq _ _ _ _ _ (ha w hw) (ha v hv), bit_eq _ _ _ _ _ (hb w hw) (hb v hv)] at ej
    rw [bit_eq _ _ _ _ _ (ha w hw) (ha v hv), bit_eq _ _ _ _ _ (hc w hw) (hc v hv)] at ek
    intro p hp
    rcases (show p = i ∨ p = j ∨ p = k by simpa [S] using hp) with rfl | rfl | rfl
    · rfl
    · exact ej
    · exact ek
  have same_word (w v : Word) (hw : w ∈ lowWords B) (hv : v ∈ lowWords B)
      (e : group w = group v) (h : w i = v i) (g : w l = v l) : w = v := by
    funext p
    by_cases hp : p ∈ S
    · exact (same w v hw hv e p hp).mp h
    · rwa [outside p hp]
  have cross (w v : Word) (hw : w ∈ lowWords B) (hv : v ∈ lowWords B)
      (e : group w = group v) (h : w i ≠ v i) : w l = v l := by
    obtain ⟨p,hp⟩ := low_words_intersect cov w hw v hv
    have out : p ∉ S := fun s => h ((same w v hw hv e p s).mpr hp)
    rwa [outside p out] at hp
  have triple (w v : Word) (hw : w ∈ lowWords B) (hv : v ∈ lowWords B)
      (e : group w = group v) (h : w i = v i) (ne : w ≠ v) :
      (univ.filter fun p => w p = v p).card = 3 := by
    have eq : (univ.filter fun p => w p = v p) = S := by
      ext p
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro hp
        by_contra out
        rw [outside p out] at hp
        exact ne (same_word w v hw hv e h hp)
      · intro hp
        exact (same w v hw hv e p hp).mp h
    rwa [eq]
  rw [card_eq_sum_card_fiberwise (f := group) (t := univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : Bool × Bool, 2 := sum_le_sum fun g _ => ?_
    _ = 8 := by decide
  by_contra! hg
  obtain ⟨w,hw,v,hv,u,hu,wv,wu,vu⟩ := two_lt_card.mp hg
  obtain ⟨hw,gw⟩ := mem_filter.mp hw
  obtain ⟨hv,gv⟩ := mem_filter.mp hv
  obtain ⟨hu,gu⟩ := mem_filter.mp hu
  have ev := gw.trans gv.symm
  have eu := gw.trans gu.symm
  have e := gv.trans gu.symm
  by_cases h : w i = v i
  · by_cases h' : w i = u i
    · exact vu (word_triple_partners full cov hw hv hu
        (triple w v hw hv ev h wv) (triple w u hw hu eu h' wu))
    · exact wv (same_word w v hw hv ev h ((cross w u hw hu eu h').trans
        (cross v u hv hu e (fun x => h' (h.trans x))).symm))
  · by_cases h' : w i = u i
    · exact wu (same_word w u hw hu eu h' ((cross w v hw hv ev h).trans
        (cross u v hu hv e.symm (fun x => h (h'.trans x))).symm))
    · have E : v i = u i := by
        rcases ha w hw with x | x <;> rcases ha v hv with y | y <;>
          rcases ha u hu with z | z <;> grind
      exact vu (same_word v u hv hu e E ((cross w v hw hv ev h).symm.trans
        (cross w u hw hu eu h')))

#print axioms three_thin_bound
end CoverForty.PencilRows
