module

public import FivePoint004.Specification
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace FivePoint

variable {p : ℕ}

def offdiag (B : Finset (ZMod p)) : Finset (ZMod p) :=
  B.offDiag.image fun q => q.1 + q.1 - q.2

theorem mem_offdiag {B : Finset (ZMod p)} {z : ZMod p} :
    z ∈ offdiag B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a + a - b = z := by
  simp only [offdiag, mem_image, mem_offDiag, Prod.exists]
  grind

private lemma midpoint {B : Finset (ZMod p)} (hf : SparseSpec.progressionFree B)
    {a b c : ZMod p} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (h : a + c = b + b) :
    a = b := by
  have he : a + (b - a) = b := by abel
  have he' : a + (b - a) + (b - a) = c := by
    calc
      _ = b + b - a := by abel
      _ = c := by rw [← h]; abel
  exact (sub_eq_zero.mp (hf a ha _ (by rw [he]; exact hb) (by rw [he']; exact hc))).symm

theorem disjoint_offdiag (B : Finset (ZMod p)) (hf : SparseSpec.progressionFree B) :
    Disjoint B (offdiag B) := by
  rw [disjoint_left]
  intro z hz h
  obtain ⟨a, ha, b, hb, hab, he⟩ := mem_offdiag.mp h
  have hsum : z + b = a + a := by rw [← he]; abel
  have hza := midpoint hf hz ha hb hsum
  exact hab (midpoint hf hb ha hz (by rw [add_comm]; exact hsum)).symm

theorem card_reflected_of_progressionFree (B : Finset (ZMod p))
    (hf : SparseSpec.progressionFree B) :
    (SparseSpec.reflected B).card = B.card + (offdiag B).card := by
  have h : SparseSpec.reflected B = B ∪ offdiag B := by
    unfold SparseSpec.reflected offdiag
    rw [← diag_union_offDiag, image_union, image_diag]
    simp
  rw [h, card_union_of_disjoint (disjoint_offdiag B hf)]

def TemplateOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 29 ≤ p → ∀ x y : ZMod p,
    let B : Finset (ZMod p) := {0, 1, 3, x, y}
    B.card = 5 → SparseSpec.progressionFree B → 17 ≤ (SparseSpec.reflected B).card

def TemplateTwo : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 29 ≤ p → ∀ x y : ZMod p,
    let B : Finset (ZMod p) := {0, 1, x, x+2, y}
    B.card = 5 → SparseSpec.progressionFree B → 17 ≤ (SparseSpec.reflected B).card

private lemma complete {α : Type*} [DecidableEq α] {B S : Finset α}
    (h : S ⊆ B) (hc : (B \ S).card = 2) :
    ∃ x y, B = insert x (insert y S) := by
  obtain ⟨x, y, _, he⟩ := card_eq_two.mp hc
  refine ⟨x, y, ?_⟩
  have hu := sdiff_union_of_subset h
  rw [he] at hu
  ext z
  have hz := congrArg (fun t : Finset α => z ∈ t) hu
  simp only [mem_insert, mem_union, mem_singleton] at hz ⊢
  tauto

private lemma complete' {α : Type*} [DecidableEq α] {B S : Finset α}
    (h : S ⊆ B) (hc : (B \ S).card = 1) :
    ∃ y, B = insert y S := by
  obtain ⟨y, he⟩ := card_eq_one.mp hc
  refine ⟨y, ?_⟩
  have hu := sdiff_union_of_subset h
  rw [he] at hu
  ext z
  have hz := congrArg (fun t : Finset α => z ∈ t) hu
  simp only [mem_insert, mem_union, mem_singleton] at hz ⊢
  tauto

section Prime

variable [Fact p.Prime]

def affine (a b z : ZMod p) : ZMod p := (b-a)⁻¹ * (z-a)

theorem affine_injective {a b : ZMod p} (hab : a ≠ b) : Function.Injective (affine a b) := by
  intro x y h
  unfold affine at h
  have hn : (b-a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab.symm)
  exact sub_left_inj.mp (mul_left_cancel₀ hn h)

@[simp] theorem affine_zero (a b : ZMod p) : affine a b a = 0 := by simp [affine]

@[simp] theorem affine_one {a b : ZMod p} (hab : a ≠ b) : affine a b b = 1 := by
  simp [affine, sub_ne_zero.mpr hab.symm]

private lemma affine_reflect (a b x y : ZMod p) :
    affine a b (x+x-y) = affine a b x + affine a b x - affine a b y := by
  unfold affine
  ring

theorem reflected_image_affine (B : Finset (ZMod p)) (a b : ZMod p) :
    SparseSpec.reflected (B.image (affine a b)) =
      (SparseSpec.reflected B).image (affine a b) := by
  ext z
  simp only [SparseSpec.reflected, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, y, ⟨hx, hy⟩, rfl⟩, affine_reflect _ _ _ _⟩
  · rintro ⟨_, ⟨x, y, ⟨hx, hy⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩, (affine_reflect _ _ _ _).symm⟩

theorem progressionFree_image_affine {B : Finset (ZMod p)} {a b : ZMod p}
    (hab : a ≠ b) (hf : SparseSpec.progressionFree B) :
    SparseSpec.progressionFree (B.image (affine a b)) := by
  intro x hx d hy hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, ev⟩ := mem_image.mp hy
  obtain ⟨w, hw, ew⟩ := mem_image.mp hz
  have h : affine a b (v+v-w) = affine a b u := by
    rw [affine_reflect, ev, ew]
    abel
  have hm := affine_injective hab h
  have hsum : u+w=v+v := by rw [← hm]; abel
  have huv := midpoint hf hu hv hw hsum
  rw [← huv] at ev
  exact add_left_cancel (show affine a b u + d = affine a b u + 0 by simpa using ev.symm)

theorem normalize_pair (B : Finset (ZMod p)) (hc : B.card = 5)
    (hf : SparseSpec.progressionFree B) :
    ∃ C : Finset (ZMod p), C.card = 5 ∧ 0 ∈ C ∧ 1 ∈ C ∧
      SparseSpec.progressionFree C ∧
      (SparseSpec.reflected C).card = (SparseSpec.reflected B).card := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < B.card)
  refine ⟨B.image (affine a b), ?_, ?_, ?_, progressionFree_image_affine hab hf, ?_⟩
  · rwa [card_image_of_injective _ (affine_injective hab)]
  · exact mem_image.mpr ⟨a, ha, affine_zero a b⟩
  · exact mem_image.mpr ⟨b, hb, affine_one hab⟩
  · rw [reflected_image_affine, card_image_of_injective _ (affine_injective hab)]

private lemma collision (B : Finset (ZMod p)) (hc : B.card = 5)
    (hf : SparseSpec.progressionFree B) (hr : (SparseSpec.reflected B).card < 17) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ d ∧
      a+a-b = c+c-d := by
  have hsmall : (offdiag B).card < B.offDiag.card := by
    rw [offDiag_card, hc]
    have h := card_reflected_of_progressionFree B hf
    omega
  obtain ⟨⟨a,b⟩, ha, ⟨c,d⟩, hb, hn, he⟩ := exists_ne_map_eq_of_card_image_lt hsmall
  obtain ⟨ha', hb', hab⟩ := mem_offDiag.mp ha
  obtain ⟨hc', hd', hcd⟩ := mem_offDiag.mp hb
  change a+a-b = c+c-d at he
  refine ⟨a, ha', b, hb', c, hc', d, hd', hab, hcd, ?_, ?_, he⟩
  · intro eq
    subst c
    exact hn (Prod.ext rfl (sub_right_inj.mp he))
  · intro eq
    subst d
    have hp2 : (p : ℕ) ≠ 2 := by
      intro hp2
      subst p
      have hh := card_le_univ B
      simp [hc] at hh
    have ht : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      have hprime := (Fact.out : p.Prime).two_le
      omega
    exact hn (Prod.ext (mul_left_cancel₀ ht (by simpa [two_mul] using sub_left_inj.mp he)) rfl)

end Prime

section Prime

variable [Fact p.Prime]

private lemma shared_template (B : Finset (ZMod p)) (hc : B.card = 5)
    (hf : SparseSpec.progressionFree B) (hp : 29 ≤ p)
    {a b d : ZMod p} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (he : a+a-b = b+b-d) :
    ∃ C : Finset (ZMod p), C.card = 5 ∧ SparseSpec.progressionFree C ∧
      (SparseSpec.reflected C).card = (SparseSpec.reflected B).card ∧
      ∃ x y, C = {0, 1, 3, x, y} := by
  let C := B.image (affine a b)
  have hC : C.card = 5 := by simpa [C, card_image_of_injective _ (affine_injective hab)] using hc
  have fC : SparseSpec.progressionFree C := progressionFree_image_affine hab hf
  have rC : (SparseSpec.reflected C).card = (SparseSpec.reflected B).card := by
    change (SparseSpec.reflected (B.image (affine a b))).card = _
    rw [reflected_image_affine, card_image_of_injective _ (affine_injective hab)]
  have h0 : (0 : ZMod p) ∈ C := mem_image.mpr ⟨a, ha, affine_zero a b⟩
  have h1 : (1 : ZMod p) ∈ C := mem_image.mpr ⟨b, hb, affine_one hab⟩
  have h3 : (3 : ZMod p) ∈ C := by
    refine mem_image.mpr ⟨d, hd, ?_⟩
    have H := congrArg (affine a b) he
    rw [affine_reflect, affine_reflect, affine_zero, affine_one hab] at H
    linear_combination H
  have p2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have p3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp hz))
  have h13 : (1 : ZMod p) ≠ 3 := by
    intro heq
    apply p2
    linear_combination -heq
  have hsub : ({0,1,3} : Finset (ZMod p)) ⊆ C := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3card : ({0,1,3} : Finset (ZMod p)).card = 3 := by
    simp [p3.symm, h13]
  obtain ⟨x,y,heq⟩ := complete hsub (by rw [card_sdiff_of_subset hsub, hC, h3card])
  refine ⟨C,hC,fC,rC,x,y,?_⟩
  rw [heq]
  ext z
  simp only [mem_insert, mem_singleton]
  tauto

theorem reflection_ge_seventeen (one : TemplateOne) (two : TemplateTwo)
    (hp : 29 ≤ p) (B : Finset (ZMod p)) (hc : B.card = 5)
    (hf : SparseSpec.progressionFree B) : 17 ≤ (SparseSpec.reflected B).card := by
  by_contra! hr
  obtain ⟨a,ha,b,hb,c,hc',d,hd,hab,hcd,hac,hbd,he⟩ := collision B hc hf hr
  by_cases hbc : b = c
  · subst c
    obtain ⟨C,hC,fC,rC,x,y,hes⟩ := shared_template B hc hf hp ha hb hd hab he
    rw [← rC, hes] at hr
    rw [hes] at hC fC
    exact (one p hp x y hC fC).not_gt hr
  by_cases hda : d = a
  · subst d
    obtain ⟨C,hC,fC,rC,x,y,hes⟩ := shared_template B hc hf hp hc' ha hb hcd he.symm
    rw [← rC, hes] at hr
    rw [hes] at hC fC
    exact (one p hp x y hC fC).not_gt hr
  let C := B.image (affine c a)
  let x := affine c a d
  have hC : C.card = 5 := by simpa [C, card_image_of_injective _ (affine_injective hac.symm)] using hc
  have fC : SparseSpec.progressionFree C := progressionFree_image_affine hac.symm hf
  have rC : (SparseSpec.reflected C).card = (SparseSpec.reflected B).card := by
    change (SparseSpec.reflected (B.image (affine c a))).card = _
    rw [reflected_image_affine, card_image_of_injective _ (affine_injective hac.symm)]
  have hm : affine c a b = x+2 := by
    have H := congrArg (affine c a) he
    rw [affine_reflect, affine_reflect, affine_zero, affine_one hac.symm] at H
    dsimp [x]
    linear_combination -H
  have h0 : (0 : ZMod p) ∈ C := mem_image.mpr ⟨c,hc',affine_zero c a⟩
  have h1 : (1 : ZMod p) ∈ C := mem_image.mpr ⟨a,ha,affine_one hac.symm⟩
  have hx : x ∈ C := mem_image.mpr ⟨d,hd,rfl⟩
  have hx2 : x+2 ∈ C := mem_image.mpr ⟨b,hb,hm⟩
  let S : Finset (ZMod p) := {0,1,x,x+2}
  have hS : S ⊆ C := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hX0 : x ≠ 0 := by
    intro h
    apply hcd
    exact (affine_injective hac.symm (h.trans (affine_zero c a).symm)).symm
  have hX1 : x ≠ 1 := by
    intro h
    exact hda (affine_injective hac.symm (h.trans (affine_one hac.symm).symm))
  have hX20 : x+2 ≠ 0 := by
    intro h
    exact hbc (affine_injective hac.symm (hm.trans (h.trans (affine_zero c a).symm)))
  have hX21 : x+2 ≠ 1 := by
    intro h
    exact hab (affine_injective hac.symm (hm.trans (h.trans (affine_one hac.symm).symm))).symm
  have hX2 : x ≠ x+2 := by
    intro h
    exact hbd (affine_injective hac.symm (hm.trans h.symm))
  have hSc : S.card = 4 := by
    simp [S, hX0.symm, hX1.symm, hX20.symm, hX21.symm, hX2]
  obtain ⟨y,heq⟩ := complete' hS (by rw [card_sdiff_of_subset hS, hC, hSc])
  have hes : C = ({0,1,x,x+2,y} : Finset (ZMod p)) := by
    rw [heq]
    ext z
    simp only [S, mem_insert, mem_singleton]
    tauto
  rw [← rC, hes] at hr
  rw [hes] at hC fC
  exact (two p hp x y hC fC).not_gt hr

end Prime

end FivePoint
