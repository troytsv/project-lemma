module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

namespace BasisSpan014
open DihedralGroup
variable {n : ℕ}

/-- The quotient convention r(-x) makes the mixed exponent operation addition. -/
def rotationEmbedding (n : ℕ) : ZMod n ↪ DihedralGroup n :=
  ⟨fun i => r (-i), fun _ _ h => neg_injective (r.inj h)⟩

def reflectionEmbedding (n : ℕ) : ZMod n ↪ DihedralGroup n := ⟨sr, fun _ _ h => sr.inj h⟩

noncomputable def rotations (S : Finset (DihedralGroup n)) : Finset (ZMod n) := by
  classical exact S.preimage (rotationEmbedding n) (rotationEmbedding n).injective.injOn

noncomputable def reflections (S : Finset (DihedralGroup n)) : Finset (ZMod n) := by
  classical exact S.preimage (reflectionEmbedding n) (reflectionEmbedding n).injective.injOn

@[simp] theorem mem_rotations (S : Finset (DihedralGroup n)) (i : ZMod n) :
    i ∈ rotations S ↔ r (-i) ∈ S := Finset.mem_preimage
@[simp] theorem mem_reflections (S : Finset (DihedralGroup n)) (i : ZMod n) :
    i ∈ reflections S ↔ sr i ∈ S := Finset.mem_preimage

def Mixed (A B : Finset (ZMod n)) := ∀ z, ∃ x ∈ A, ∃ y ∈ B, x+y=z
def Same (A B : Finset (ZMod n)) := ∀ z,
  (∃ x ∈ A, ∃ y ∈ A, x-y=z) ∨ (∃ x ∈ B, ∃ y ∈ B, x-y=z)

theorem split_basis [NeZero n] {S : Finset (DihedralGroup n)}
    (hS : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) :
    (rotations S).card+(reflections S).card=S.card ∧
    n ≤ (rotations S).card*(reflections S).card ∧
    Mixed (rotations S) (reflections S) ∧ Same (rotations S) (reflections S) := by
  classical
  let eA := rotationEmbedding n
  let eB := reflectionEmbedding n
  let A := rotations S
  let B := reflections S
  have memA (i : ZMod n) : i ∈ A ↔ r (-i) ∈ S := mem_rotations S _
  have memB (i : ZMod n) : i ∈ B ↔ sr i ∈ S := mem_reflections S _
  have rot {i : ZMod n} (hi : r i ∈ S) : -i ∈ A := (memA _).2 (by simpa using hi)
  have ref {i : ZMod n} (hi : sr i ∈ S) : i ∈ B := (memB _).2 hi
  have part : A.map eA ∪ B.map eB = S := by
    ext g
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact (memA _).1 ha
      · exact (memB _).1 hb
    · intro hg
      cases g with
      | r i => exact Or.inl ⟨-i, rot hg, by change r (-(-i)) = r i; simp⟩
      | sr i => exact Or.inr ⟨i, ref hg, rfl⟩
  have disj : Disjoint (A.map eA) (B.map eB) := by
    rw [Finset.disjoint_left]
    intro g ha hb
    rcases Finset.mem_map.mp ha with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b, _, h⟩
    cases h
  have hsize : A.card+B.card=S.card := by
    rw [← part, Finset.card_union_of_disjoint disj, Finset.card_map, Finset.card_map]
  let sum := fun z : ↥A × ↥B => z.1.val + z.2.val
  have onto : Function.Surjective sum := by
    intro d
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (sr d)
    cases x with
    | r i =>
      cases y with
      | r j => simp at hxy
      | sr j =>
        refine ⟨(⟨-i, rot hx⟩, ⟨j, ref hy⟩), ?_⟩
        change -i + j = d
        have hh : j - i = d := sr.inj (by simpa only [inv_sr, r_mul_sr] using hxy)
        simpa [sub_eq_add_neg, add_comm] using hh
    | sr i =>
      cases y with
      | r j =>
        refine ⟨(⟨-j, rot hy⟩, ⟨i, ref hx⟩), ?_⟩
        change -j + i = d
        simpa only [add_comm] using sr.inj (by simpa only [inv_r, sr_mul_r] using hxy)
      | sr j => simp at hxy
  have hprod : n ≤ A.card*B.card := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_coe] using
      Fintype.card_le_of_surjective sum onto
  refine ⟨hsize,hprod,?_,?_⟩
  · intro z
    obtain ⟨⟨x,y⟩,hxy⟩ := onto z
    exact ⟨x.val,x.property,y.val,y.property,hxy⟩
  · intro d
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (r d)
    cases x with
    | r i =>
      cases y with
      | r j =>
        refine Or.inl ⟨-j, rot hy, -i, rot hx, ?_⟩
        simpa [sub_eq_add_neg, add_comm] using r.inj (by simpa only [inv_r, r_mul_r] using hxy)
      | sr j => simp at hxy
    | sr i =>
      cases y with
      | r j => simp at hxy
      | sr j =>
        exact Or.inr ⟨j, ref hy, i, ref hx, r.inj (by simpa only [inv_sr, sr_mul_sr] using hxy)⟩

theorem swap {A B : Finset (ZMod n)} (hm : Mixed A B) (hs : Same A B) :
    Mixed B A ∧ Same B A := by
  constructor
  · intro z
    obtain ⟨x,hx,y,hy,hxy⟩ := hm z
    exact ⟨y,hy,x,hx,(add_comm _ _).trans hxy⟩
  · intro z
    exact (hs z).symm

/-- Independent translations of the two components and a common change of unit. -/
def affine (u : (ZMod n)ˣ) (c : ZMod n) (A : Finset (ZMod n)) : Finset (ZMod n) :=
  A.image (fun x => (u : ZMod n)*x+c)

@[simp] theorem card_affine (u : (ZMod n)ˣ) (c : ZMod n) (A : Finset (ZMod n)) :
    (affine u c A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  have eq : (u : ZMod n)*x = (u : ZMod n)*y := add_right_cancel h
  have eq' := congrArg ((↑u⁻¹ : ZMod n) * ·) eq
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using eq'

theorem affine_coverage {A B : Finset (ZMod n)} (hm : Mixed A B) (hs : Same A B)
    (u : (ZMod n)ˣ) (c f : ZMod n) :
    Mixed (affine u c A) (affine u f B) ∧ Same (affine u c A) (affine u f B) := by
  constructor
  · intro z
    obtain ⟨x,hx,y,hy,hxy⟩ := hm ((↑u⁻¹ : ZMod n)*(z-c-f))
    refine ⟨_,Finset.mem_image_of_mem _ hx,_,Finset.mem_image_of_mem _ hy,?_⟩
    calc
      _ = (u : ZMod n)*(x+y)+c+f := by ring
      _ = z := by rw [hxy, ← mul_assoc, Units.mul_inv, one_mul]; ring
  · intro z
    have leg (T : Finset (ZMod n)) (s : ZMod n)
        (h : ∃ x ∈ T, ∃ y ∈ T, x-y=(↑u⁻¹ : ZMod n)*z) :
        ∃ x ∈ affine u s T, ∃ y ∈ affine u s T, x-y=z := by
      obtain ⟨x,hx,y,hy,hxy⟩ := h
      refine ⟨_,Finset.mem_image_of_mem _ hx,_,Finset.mem_image_of_mem _ hy,?_⟩
      calc
        _ = (u : ZMod n)*(x-y) := by ring
        _ = z := by rw [hxy, ← mul_assoc, Units.mul_inv, one_mul]
    exact (hs ((↑u⁻¹ : ZMod n)*z)).imp (leg A c) (leg B f)

/-- The exponents of a translated progression with invertible step. -/
def InProgression (A : Finset (ZMod n)) (m : ℕ) : Prop :=
  ∃ c : ZMod n, ∃ u : (ZMod n)ˣ, ∀ x ∈ A, ∃ j : ℕ, j<m ∧ x=c+(u : ZMod n)*j

theorem normalize [NeZero n] {A B : Finset (ZMod n)} {m : ℕ}
    (hm : Mixed A B) (hs : Same A B) (hA : InProgression A m) :
    ∃ C D : Finset (ZMod n), C.card=A.card ∧ D.card=B.card ∧ Mixed C D ∧ Same C D ∧
      ∀ x ∈ C, x.val<m := by
  obtain ⟨c,u,h⟩ := hA
  let w : ZMod n := -(↑u⁻¹ : ZMod n)*c
  obtain ⟨hM,hS⟩ := affine_coverage hm hs u⁻¹ w 0
  refine ⟨affine u⁻¹ w A,affine u⁻¹ 0 B,card_affine ..,card_affine ..,hM,hS,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,hj,rfl⟩ := h x hx
  have eq : (↑u⁻¹ : ZMod n)*(c+(u : ZMod n)*j)+w=(j : ZMod n) := by
    dsimp [w]
    rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]
    ring
  change ((↑u⁻¹ : ZMod n)*(c+(u : ZMod n)*j)+w).val < m
  rw [eq,ZMod.val_natCast]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hj

noncomputable def component (S : Finset (DihedralGroup n)) (useReflections : Bool) : Finset (ZMod n) :=
  if useReflections then reflections S else rotations S

/-- An actual rotation or reflection component in the unnegated convention. -/
def PhysicalProgression (S : Finset (DihedralGroup n)) (useReflections : Bool) (m : ℕ) : Prop :=
  ∃ c : ZMod n, ∃ u : (ZMod n)ˣ, ∀ x : ZMod n,
    (if useReflections then sr x else r x) ∈ S → ∃ j : ℕ, j<m ∧ x=c+(u : ZMod n)*j

theorem progression_component {S : Finset (DihedralGroup n)} {side : Bool} {m : ℕ}
    (h : PhysicalProgression S side m) : InProgression (component S side) m := by
  obtain ⟨c,u,h⟩ := h
  cases side with
  | false =>
    refine ⟨-c,-u,?_⟩
    intro x hx
    obtain ⟨j,hj,he⟩ := h (-x) ((mem_rotations S x).mp hx)
    refine ⟨j,hj,?_⟩
    have ee := congrArg Neg.neg he
    simpa only [neg_neg, neg_add, Units.val_neg, neg_mul] using ee
  | true =>
    exact ⟨c,u,fun x hx => h x ((mem_reflections S x).mp hx)⟩

theorem normalize_basis [NeZero n] {S : Finset (DihedralGroup n)} {side : Bool} {m : ℕ}
    (basis : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) (h : PhysicalProgression S side m) :
    ∃ C D : Finset (ZMod n), C.card=(component S side).card ∧
      D.card=(component S (!side)).card ∧ C.card+D.card=S.card ∧ n≤C.card*D.card ∧
      Mixed C D ∧ Same C D ∧ ∀ x ∈ C, x.val<m := by
  obtain ⟨size,prod,mix,same⟩ := split_basis basis
  have ordered : Mixed (component S side) (component S (!side)) ∧
      Same (component S side) (component S (!side)) := by
    cases side with
    | false => exact ⟨mix,same⟩
    | true => exact swap mix same
  obtain ⟨C,D,hC,hD,hM,hS,hi⟩ := normalize ordered.1 ordered.2 (progression_component h)
  refine ⟨C,D,hC,hD,?_,?_,hM,hS,hi⟩
  · rw [hC,hD]
    cases side with
    | false => exact size
    | true => exact (Nat.add_comm _ _).trans size
  · rw [hC,hD]
    cases side with
    | false => exact prod
    | true => exact prod.trans_eq (Nat.mul_comm _ _)

/-- Count the bounded component's signed interval and the other component's
    ordered pairs of different elements. The diagonal contributes only zero. -/
theorem interval_capacity [NeZero n] {A B : Finset (ZMod n)} {m : ℕ} (hm : 0<m)
    (hs : Same A B) (interval : ∀ a ∈ A, a.val<m) :
    n ≤ 2*m-1+B.card*(B.card-1) := by
  classical
  let I := (Finset.range (2*m-1)).image (fun i : ℕ => (i : ZMod n) - ((m-1 : ℕ) : ZMod n))
  let O := B.offDiag.image (fun p => p.1-p.2)
  have h0 : (0 : ZMod n) ∈ I := by
    exact Finset.mem_image.mpr ⟨m-1, Finset.mem_range.mpr (by omega), sub_self _⟩
  have sub : Finset.univ ⊆ I ∪ O := by
    intro d _
    rcases hs d with ⟨x,hx,y,hy,rfl⟩ | ⟨x,hx,y,hy,rfl⟩
    · have lx := interval x hx
      have ly := interval y hy
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨x.val+(m-1-y.val),Finset.mem_range.mpr (by omega),?_⟩
      simp only [Nat.cast_add,Nat.cast_sub (show y.val≤m-1 by omega),ZMod.natCast_zmod_val]
      abel
    · by_cases e : x=y
      · subst y
        simpa only [sub_self] using Finset.mem_union_left O h0
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,e⟩,rfl⟩)
  have hi : I.card≤2*m-1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have ho : O.card≤B.card*(B.card-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    exact Finset.card_image_le.trans_eq (Finset.offDiag_card B)
  have counts := (Finset.card_le_card sub).trans (Finset.card_union_le I O)
  rw [Finset.card_univ,ZMod.card] at counts
  omega

end BasisSpan014
