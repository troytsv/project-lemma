module

public import Lemma028.SevenBits

@[expose] public section

namespace Seven
open Finset Reflection019

theorem mapModel {A B : Finset ℤ} (h : HasAffineShape A B) (t : ℤ) {d : ℤ}
    (hd : d ≠ 0) : HasAffineShape (A.image (affine t d)) B := by
  obtain ⟨r,m,hm,rfl⟩ := h
  refine ⟨t+d*r,d*m,mul_ne_zero hd hm,?_⟩
  rw [image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,affine]
  ring

theorem Bad.pull {A : Finset ℤ} {t d : ℤ} (h : Bad (A.image (affine t d))) (hd : d ≠ 0) :
    Bad A := by
  refine ⟨(card_image_of_injective _ (affine_injective t hd)).symm.trans h.n,
    (progressionFree_image_affine_iff _ _ hd).mp h.ap,(score_image A t hd).symm.trans_le h.hi,
    fun hm => h.notP (mapModel hm t hd),?_⟩
  rcases h.issue with ⟨lo,ne⟩|no
  · exact Or.inl ⟨(score_image A t hd).symm.trans_le lo,fun hh => ne (mapModel hh t hd)⟩
  · exact Or.inr (mt (drop_image A t hd).mpr no)

set_option maxRecDepth 40000 in
theorem dropQ : Drop Q := by
  refine ⟨10,by decide,?_⟩
  unfold score Q
  decide +kernel

theorem Bad.notQ {A : Finset ℤ} (h : Bad A) : ¬ HasAffineShape A Q := by
  rintro ⟨t,d,hd,rfl⟩
  rcases h.issue with ⟨_,ne⟩|no
  · exact ne ⟨t,d,hd,rfl⟩
  · exact no ((drop_image _ _ hd).mpr dropQ)
end Seven

namespace ZoneSeven
open Finset Packed019 Reflection019 Seven

private theorem upper (xs : List ℕ) (m : ℕ) :
    m ≤ xs.foldl max m ∧ ∀ x ∈ xs, x ≤ xs.foldl max m := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have ⟨u,v⟩ := ih (max m a)
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨le_trans (le_max_left _ _) u,fun x hx => hx.elim
      (fun e => e.le.trans ((le_max_right _ _).trans u)) (v x)⟩

private theorem lower (xs : List ℕ) (m : ℕ) :
    xs.foldl min m ≤ m ∧ ∀ x ∈ xs, xs.foldl min m ≤ x := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have ⟨u,v⟩ := ih (min m a)
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨le_trans u (min_le_left _ _),fun x hx => hx.elim
      (fun e => (le_trans u (min_le_right _ _)).trans e.ge) (v x)⟩

private theorem mask_sets {xs ys : List ℕ} (h : mask xs = mask ys) : pts xs = pts ys := by
  have e : xs.toFinset = ys.toFinset := by
    rw [mask_pack,mask_pack] at h
    ext x
    simp only [List.mem_toFinset,← contains_iff,h]
  rw [pts,pts,e]

private theorem excluded {xs : List ℕ} (h : Bad (pts xs)) (he : eqModel xs = true) : False := by
  let m := xs.foldl min 256
  have eq : (pts xs).image (affine (-(m:ℤ)) 1) = pts (xs.map (· - m)) := by
    ext i
    simp only [mem_image,mem_pts,List.mem_map]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have hm : m ≤ x := (lower xs 256).2 x hx
      exact ⟨_,⟨x,hx,rfl⟩,by simp only [affine,one_mul]; omega⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have hm : m ≤ x := (lower xs 256).2 x hx
      exact ⟨_,⟨x,hx,rfl⟩,by simp only [affine,one_mul]; omega⟩
  have hb := h.scale (-(m:ℤ)) one_ne_zero
  rw [eq] at hb
  simp only [eqModel,Bool.or_eq_true,beq_iff_eq] at he
  rcases he with ((e|e)|e)|e
  · exact hb.notP ⟨0,1,by decide,(mask_sets e).trans (by decide)⟩
  · exact hb.notQ ⟨0,1,by decide,(mask_sets e).trans (by decide)⟩
  · exact hb.notP ⟨12,-1,by decide,(mask_sets e).trans (by decide)⟩
  · exact hb.notQ ⟨12,-1,by decide,(mask_sets e).trans (by decide)⟩

private theorem erase_pts {xs : List ℕ} (hlen : xs.length = 7) (hc : (pts xs).card = 7)
    {z : ℕ} (hz : z ∈ xs) : pts (xs.erase z) = (pts xs).erase (z : ℤ) := by
  have hu : pts xs = insert (z : ℤ) (pts (xs.erase z)) := by
    ext w
    rw [mem_insert,mem_pts,mem_pts]
    constructor
    · rintro ⟨n,hn,rfl⟩
      by_cases he : n=z
      · exact Or.inl (congrArg _ he)
      · exact Or.inr ⟨n,(List.mem_erase_of_ne he).mpr hn,rfl⟩
    · rintro (rfl|⟨n,hn,rfl⟩)
      · exact ⟨z,hz,rfl⟩
      · exact ⟨n,List.mem_of_mem_erase hn,rfl⟩
  have hab : (z : ℤ) ∉ pts (xs.erase z) := by
    intro hz'
    have hle : (pts (xs.erase z)).card ≤ (xs.erase z).length :=
      card_image_le.trans (List.toFinset_card_le _)
    rw [List.length_erase_of_mem hz] at hle
    rw [hu,insert_eq_of_mem hz'] at hc
    omega
  rw [hu,erase_insert hab]

theorem leaf_sound {xs : List ℕ} (hlen : xs.length = 7) (pass : leaf xs = true) :
    ¬ Bad (pts xs) := by
  intro h
  have bound := (upper xs 0).2
  have cnt := correct bound h.n.le
  have nod : mask xs % 63 = 7 := by rw [mask_pack,pack_mod,← card_pts,h.n]
  have high : ¬36 < Seven.score (pts xs) := not_lt.mpr h.hi
  simp only [leaf,cnt,nod,noProg bound h.ap,decide_eq_false high,bne_self_eq_false,
    Bool.false_or] at pass
  split at pass
  · exact excluded h pass
  · rename_i big
    obtain ⟨i,hi,le⟩ := List.any_eq_true.mp pass
    have eq := erase_pts hlen h.n hi
    have small : (pts (xs.erase i)).card ≤ 7 := by
      rw [eq]
      exact (card_le_card (erase_subset _ _)).trans h.n.le
    rw [correct (fun _ hj => bound _ (List.mem_of_mem_erase hj)) small,eq] at le
    have hd : Drop (pts xs) := ⟨_,mem_pts.mpr ⟨i,hi,rfl⟩,of_decide_eq_true le⟩
    exact h.issue.elim (fun he => big he.1) (fun hn => hn hd)

end ZoneSeven
