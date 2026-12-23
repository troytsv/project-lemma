module

public import Lemma030.Affine

@[expose] public section

/-!
A line is given by its constant term and slope. If two selected values
coincide, clearing the difference of their slopes gives a set of ordinary
integers. A short interval of integer reflections is then enough.
-/

namespace Reflection
open Finset

instance decidableFree {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    Decidable (Free A) := by unfold Free; infer_instance

abbrev Line := ℤ × ℤ

variable {p : ℕ} [Fact p.Prime]

def atParam (t : ZMod p) (l : Line) := (l.1 : ZMod p) + l.2*t
def points (L : Finset Line) (t : ZMod p) := L.image (atParam t)
def integral (L : Finset Line) (d : Line) :=
  L.image fun l => d.2*l.1 - d.1*l.2

abbrev secure (n k : ℕ) (S : Finset ℤ) :=
  S.card ≠ n ∨ ¬ Free S ∨
    ∃ a ∈ values S, k ≤ #{x ∈ values S | a ≤ x ∧ x < a+23}

abbrev testLine (L : Finset Line) (n k : ℕ) (d : Line) :=
  (d.2 = 0 ∧ d.1.natAbs < 23) ∨
  (d.2 ≠ 0 ∧ d.2.natAbs < 23 ∧ secure n k (integral L d))

abbrev windows (L V : Finset Line) (n k : ℕ) :=
  L.card = n ∧ V ⊆ values L ∧ k ≤ V.card ∧
    ∀ d ∈ D V, testLine L n k d

private lemma cast_inj {x y : ℤ} (hd : (y-x).natAbs < p)
    (he : (x : ZMod p) = y) : x = y := by
  have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by simpa using hd))).symm

private lemma small_lift {x : ℤ} (hd : x.natAbs < p)
    (he : (x : ZMod p) = 0) : x = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp he)
    (by simpa using hd)

private lemma window_lift {S : Finset ℤ} {n k : ℕ} (hp : 23 ≤ p)
    (hw : secure n k S) (hs : S.card ≤ n)
    (hc : (S.image (Int.cast : ℤ → ZMod p)).card = n)
    (hf : Free (S.image (Int.cast : ℤ → ZMod p))) :
    k ≤ (values (S.image (Int.cast : ℤ → ZMod p))).card := by
  have he : (S.image (Int.cast : ℤ → ZMod p)).card = S.card :=
    le_antisymm card_image_le (by omega)
  have hi := card_image_iff.mp he
  have hh : Free S := by
    intro a ha b hb c hc' ht
    exact hi ha hb (hf _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
      _ (mem_image_of_mem _ hc') (by rw [← Int.cast_add, ← Int.cast_add, ht]))
  obtain ⟨a,_,ha⟩ := (hw.resolve_left (by omega)).resolve_left (not_not.mpr hh)
  let U := {x ∈ values S | a ≤ x ∧ x < a+23}
  have hin : Set.InjOn (Int.cast : ℤ → ZMod p) ↑U := by
    intro x hx y hy hyx
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    exact cast_inj (by omega) hyx
  have hs' : U.image (Int.cast : ℤ → ZMod p) ⊆
      values (S.image (Int.cast : ℤ → ZMod p)) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨b,c⟩,hbc,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact mem_image.mpr ⟨(b,c),mem_product.mpr
      ⟨mem_image_of_mem _ hb,mem_image_of_mem _ hc⟩,by simp⟩
  have hu := card_le_card hs'
  rw [card_image_of_injOn hin] at hu
  exact ha.trans hu

lemma values_points (L : Finset Line) (t : ZMod p) :
    values (points L t) = points (values L) t := by
  ext z
  have hv : ∀ a b : Line, atParam t (a+a-b) =
      atParam t a + atParam t a - atParam t b := by
    intro a b
    simp [atParam]
    ring
  simp only [values,points,mem_image,mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩,rfl⟩
    change atParam t a = x at he
    change atParam t b = y at hf
    subst x y
    exact ⟨_,⟨(a,b),⟨ha,hb⟩,rfl⟩,hv a b⟩
  · rintro ⟨_,⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,rfl⟩
    exact ⟨(atParam t a,atParam t b),⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,(hv a b).symm⟩

private lemma integral_image {d : Line} (L : Finset Line) (t : ZMod p)
    (hd : atParam t d = 0) :
    (integral L d).image (Int.cast : ℤ → ZMod p) = copy (points L t) 0 d.2 := by
  rw [integral,copy,points,image_image,image_image]
  apply image_congr
  intro l _
  have he : (d.1 : ZMod p) = -(d.2*t) := eq_neg_of_add_eq_zero_left hd
  simp only [Function.comp_apply,Int.cast_sub,Int.cast_mul,move,atParam,he]
  ring

theorem lines_sound {L V : Finset Line} {n k : ℕ} {t : ZMod p}
    (h : windows L V n k) (hp : 23 ≤ p)
    (hc : (points L t).card = n) (hf : Free (points L t)) :
    k ≤ (values (points L t)).card := by
  obtain ⟨hn,hv,hk,hw⟩ := h
  by_contra! hsmall
  have hh : ¬ Set.InjOn (atParam t) ↑V := by
    intro hi
    have hx := card_le_card (image_mono (f := atParam t) hv)
    rw [card_image_of_injOn hi] at hx
    rw [values_points] at hsmall
    exact (not_le.mpr hsmall) (hk.trans hx)
  rw [Set.InjOn] at hh
  push Not at hh
  obtain ⟨x,hx,y,hy,he,hne⟩ := hh
  have hd : y-x ∈ D V := mem_erase.mpr
    ⟨sub_ne_zero.mpr hne.symm,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  let d := y-x
  have heq : atParam t d = 0 := by
    change atParam t (y-x) = 0
    simp only [atParam,Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at he ⊢
    rw [show (y.1 : ZMod p) - x.1 + (↑y.2 - ↑x.2)*t =
      (↑y.1 + ↑y.2*t) - (↑x.1 + ↑x.2*t) by ring,he,sub_self]
  have htest : testLine L n k d := hw _ hd
  rcases htest with ⟨hz,ha⟩ | ⟨hz,ha,hs⟩
  · have he' : d.1 = 0 := small_lift (p := p) (by omega) (by simpa [atParam,hz] using heq)
    exact (mem_D.mp hd).1 (Prod.ext he' hz)
  · have hu : (d.2 : ZMod p) ≠ 0 := fun e => hz (small_lift (by omega) e)
    have hm := integral_image L t heq
    have hcard : (integral L d).card ≤ n := by rw [← hn]; exact card_image_le
    have ht := window_lift hp hs hcard (by rw [hm,copy_card _ _ hu,hc])
      (by rw [hm]; exact copy_free hf _ hu)
    rw [hm,copy_values,copy_card _ _ hu] at ht
    omega

end Reflection
