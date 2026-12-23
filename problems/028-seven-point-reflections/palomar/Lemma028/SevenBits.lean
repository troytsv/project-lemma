module

public import Lemma028.PlaneSeven
public import Lemma028.SevenBase
public import Lemma028.Packed

@[expose] public section

/-! The small kernel uses binary shifts only. These lemmas identify each bit. -/
namespace ZoneSeven
open Finset Packed019 Reflection019

def pts (xs : List ℕ) : Finset ℤ := xs.toFinset.image (fun x : ℕ => (x:ℤ))

theorem mem_pts {xs : List ℕ} {a : ℤ} :
    a ∈ pts xs ↔ ∃ x ∈ xs, (x:ℤ) = a := by simp [pts]

theorem card_pts (xs : List ℕ) : (pts xs).card = xs.toFinset.card :=
  card_image_of_injective _ Nat.cast_injective

theorem mask_pack (xs : List ℕ) : mask xs = pack xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mask,pack,mark,ih,Nat.shiftLeft_eq]

theorem mask_bit (xs : List ℕ) (k : ℕ) :
    (mask xs).testBit k = true ↔ ∃ x ∈ xs, 6*x=k := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq 1,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    grind

theorem single_flip (m x : ℕ) (xs : List ℕ) :
    flipMask m xs <<< (12*x) = mask (xs.map fun y => m-y+2*x) := by
  induction xs with
  | nil => simp [flipMask,mask]
  | cons y ys ih =>
    rw [flipMask,Nat.shiftLeft_or_distrib,ih,← Nat.shiftLeft_add,List.map_cons,mask]
    rw [show 6*(m-y)+12*x=6*(m-y+2*x) by omega]

theorem single_direct (m : ℕ) (xs : List ℕ) :
    mask xs <<< (6*m) = mask (xs.map fun y => y+m) := by
  induction xs with
  | nil => simp [mask]
  | cons y ys ih =>
    rw [mask,Nat.shiftLeft_or_distrib,ih,← Nat.shiftLeft_add,List.map_cons,mask,Nat.mul_add]

theorem spread_eq (m : ℕ) (xs us : List ℕ) :
    spread (flipMask m xs) us =
      pack (us.flatMap fun x => xs.map fun y => m-y+2*x) := by
  induction us with
  | nil => rfl
  | cons x us ih =>
    rw [spread,single_flip,mask_pack,ih,List.flatMap_cons,pack_append]

theorem correct {m : ℕ} {xs : List ℕ} (hb : ∀ x ∈ xs, x ≤ m)
    (n : (pts xs).card ≤ 7) : score m xs = Seven.score (pts xs) := by
  let out := xs.flatMap fun x => xs.map fun y => m-y+2*x
  let f := fun z : ℕ => (z:ℤ)-m
  have inj : Function.Injective f := by intro a b h; unfold f at h; omega
  have img : out.toFinset.image f = reflections (pts xs) := by
    ext z
    simp only [out,mem_image,List.mem_toFinset,List.mem_flatMap,List.mem_map,mem_reflections,mem_pts]
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      have := hb y hy
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by unfold f; omega⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      have := hb y hy
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,by unfold f; omega⟩
  have hsmall : (reflections (pts xs)).card < 63 := by
    have le : (reflections (pts xs)).card ≤ (pts xs ×ˢ pts xs).card := card_image_le
    rw [card_product] at le
    exact (le.trans (Nat.mul_le_mul n n)).trans_lt (by decide)
  rw [score,spread_eq,pack_mod,Seven.score]
  change out.toFinset.card % 63 = _
  rw [← card_image_of_injective _ inj,img,Nat.mod_eq_of_lt hsmall]

theorem noProg {m : ℕ} {xs : List ℕ} (hb : ∀ x ∈ xs, x ≤ m)
    (ap : ProgressionFree (pts xs)) : prog m xs = false := by
  simp only [prog,List.any_eq_false]
  intro x hx
  have he : (flipMask m xs <<< (12*x)) &&& (mask xs <<< (6*m)) = 1 <<< (6*(x+m)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [single_flip,single_direct,Nat.testBit_and,Nat.shiftLeft_eq 1,one_mul,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,mask_bit,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_,⟨y,hy,rfl⟩,ey⟩,⟨_,⟨z,hz,rfl⟩,ez⟩⟩
      have := hb y hy
      have := ap _ (mem_pts.mpr ⟨z,hz,rfl⟩) _ (mem_pts.mpr ⟨x,hx,rfl⟩)
        _ (mem_pts.mpr ⟨y,hy,rfl⟩) (by omega)
      omega
    · intro hk
      have := hb x hx
      exact ⟨⟨_,⟨x,hx,rfl⟩,by omega⟩,⟨_,⟨x,hx,rfl⟩,by omega⟩⟩
  simp [he]

end ZoneSeven
