import RowBudget

/-! Use whole groups for the part of a direction that can be balanced by
indexing the groups evenly with all short word labels. -/

open Finset

namespace BinaryCover

abbrev Word (d : ℕ) := Fin d → Bit

theorem words (d : ℕ) : Fintype.card (Word d) = 2 ^ d := by
  simp [Word, Bit, ZMod.card]

variable {M l : ℕ}

def address (u b : Word l) : Bit := ∑ i, u i * b i

theorem address_add (u v b : Word l) :
    address (u + v) b = address u b + address v b := by
  simp [address, add_mul, sum_add_distrib]

theorem addresses (hl : 2 ^ l ∣ M) :
    ∃ c : Fin M → Word l, ∀ u : Word l, u ≠ 0 → ∀ b : Bit,
      2 * (univ.filter fun i => address u (c i) = b).card ≤ M := by
  classical
  obtain ⟨R, hr⟩ := hl
  let e : Fin M ≃ Word l × Fin R :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, words, Fintype.card_fin,
      Fintype.card_fin, hr])
  refine ⟨fun i => (e i).1, ?_⟩
  intro u hu b
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have one : u j = 1 := (show ∀ v : Bit, v ≠ 0 → v = 1 by decide) _ hj
  let w : Word l := fun i => if i = j then 1 else 0
  have even (x : Word l) : address u (x + w) = address u x + 1 := by
    simp [address, w, mul_add, sum_add_distrib, one]
  let f : Fin M → Fin M := fun i => e.symm ((e i).1 + w, (e i).2)
  have inj : Function.Injective f := by
    intro i j h
    have hh := e.symm.injective h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
    exact e.injective (Prod.ext (add_right_cancel h₁) h₂)
  let P : Fin M → Prop := fun i => address u (e i).1 = b
  let _ : DecidablePred P := fun i => inferInstanceAs (Decidable (address u (e i).1 = b))
  have n : (univ.filter P).card ≤ (univ.filter fun i => ¬P i).card := by
    refine card_le_card_of_injOn f ?_ inj.injOn
    intro i hi
    have hi' : address u (e i).1 = b := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp [P, f, even, hi']
  have total := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at total
  change 2 * (univ.filter P).card ≤ M
  omega

end BinaryCover

/-! Different slopes give distinct exceptional normals. The address of the
exceptional group determines which of the two rows needs repair. -/

open Finset

namespace BinaryCover

abbrev Equation (d l : ℕ) (K : Type) := ((Word d × K) × Word l) × Bit

variable {K : Type} [Field K] [Fintype K] [Algebra Bit K] {M d l w : ℕ}
    (f : Word d →ₗ[Bit] K) (s : Fin M → K) (L : K →ₗ[Bit] Bit) (c : Fin M → Word l)

def slope (n : Word d × K) (i : Fin M) : K := n.2 + s i * f n.1

def response (n : (Word d × K) × Word l) (p : Fin M × K) : Bit :=
  L (slope f s n.1 p.1 * p.2) + address n.2 (c p.1)

omit [Fintype K] in
theorem response_add (n m : (Word d × K) × Word l) (p : Fin M × K) :
    response f s L c (n + m) p = response f s L c n p + response f s L c m p := by
  have hs : slope f s (n.1 + m.1) p.1 = slope f s n.1 p.1 + slope f s m.1 p.1 := by
    simp only [slope, Prod.fst_add, Prod.snd_add, map_add, mul_add]
    abel
  simp only [response, Prod.fst_add, Prod.snd_add, hs, add_mul, map_add, address_add]
  abel

def exceptions [DecidableEq K] : Finset (Equation d l K) :=
  (((univ : Finset (Fin M)) ×ˢ (univ.erase (0 : Word d))) ×ˢ (univ : Finset (Word l))).image
    (fun p => (((p.1.2, -(s p.1.1 * f p.1.2)), p.2), address p.2 (c p.1.1)))

omit [Fintype K] in
theorem exceptionCount [DecidableEq K] :
    (exceptions f s c).card ≤ M * (2 ^ d - 1) * 2 ^ l := by
  unfold exceptions
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
    card_univ, Fintype.card_fin, words, words]

omit [Fintype K] in
private theorem vanishing (hf : Function.Injective f)
    (z : Word d × K) (hz : z ≠ 0) (i : Fin M) (h : slope f s z i = 0) :
    f z.1 ≠ 0 ∧ z.2 = -(s i * f z.1) := by
  have eq : z.2 = -(s i * f z.1) := eq_neg_of_add_eq_zero_left h
  refine ⟨fun h0 => hz (Prod.ext ?_ ?_), eq⟩
  · exact hf (h0.trans (map_zero f).symm)
  · simpa [h0] using eq

omit [Fintype K] in
theorem uniqueGroup (hf : Function.Injective f) (hs : Function.Injective s)
    (z : Word d × K) (hz : z ≠ 0) {i j : Fin M}
    (hi : slope f s z i = 0) (hj : slope f s z j = 0) : i = j := by
  obtain ⟨hne, eq⟩ := vanishing f s hf z hz i hi
  apply hs
  exact mul_right_cancel₀ hne (neg_injective (eq.symm.trans (vanishing f s hf z hz j hj).2))

private theorem byGroup (z : Equation d l K) :
    (side (response f s L c z.1) z.2).card =
      ∑ i, (univ.filter fun x : K => L (slope f s z.1.1 i * x) = z.2 - address z.1.2 (c i)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  symm
  refine card_bij (fun x _ => (i, x)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mp (mem_filter.mp hx).2⟩, rfl⟩
  · intro x hx y hy heq
    exact congrArg Prod.snd heq
  · rintro ⟨j, x⟩ hx
    obtain ⟨heq, hi⟩ := mem_filter.mp hx
    change j = i at hi
    subst j
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mpr (mem_filter.mp heq).2⟩, rfl⟩

theorem sizeLimit [DecidableEq K] (hf : Function.Injective f) (hs : Function.Injective s)
    (bal : ∀ u : Word l, u ≠ 0 → ∀ b : Bit,
      2 * (univ.filter fun i => address u (c i) = b).card ≤ M)
    (hw : ∃ y, L y = 1) (hc : Fintype.card K = 2 * w)
    (z : Equation d l K) (hz : z ∈ indices ((Word d × K) × Word l)) :
    (side (response f s L c z.1) z.2).card ≤ M * w + w ∧
    (z ∉ exceptions f s c → (side (response f s L c z.1) z.2).card ≤ M * w) := by
  classical
  have hn := (index_iff z).mp hz
  by_cases hzero : z.1.1 = 0
  · have hp : z.1.2 ≠ 0 := fun h => hn (Prod.ext hzero h)
    have hh : (side (response f s L c z.1) z.2).card ≤ M * w := by
      rw [byGroup]
      calc
        _ ≤ ∑ i, if address z.1.2 (c i) = z.2 then 2 * w else 0 := by
          refine sum_le_sum fun i _ => ?_
          by_cases h : address z.1.2 (c i) = z.2
          · rw [ite_eq_left h, ← hc]
            exact (card_filter_le _ _).trans card_univ.le
          · simp [slope, hzero, eq_sub_iff_add_eq, h]
        _ ≤ _ := by
          rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          exact Nat.mul_le_mul_right w (bal _ hp z.2)
    exact ⟨hh.trans (Nat.le_add_right _ _), fun _ => hh⟩
  let full (i : Fin M) := slope f s z.1.1 i = 0 ∧ z.2 = address z.1.2 (c i)
  let E := univ.filter full
  have small : E.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    exact uniqueGroup f s hf hs z.1.1 hzero (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  have total : (side (response f s L c z.1) z.2).card ≤ M * w + E.card * w := by
    rw [byGroup]
    calc
      _ ≤ ∑ i, (w + if full i then w else 0) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : slope f s z.1.1 i = 0
        · by_cases h0 : z.2 = address z.1.2 (c i)
          · rw [ite_eq_left (show full i from ⟨hi, h0⟩)]
            exact (card_filter_le _ _).trans (by rw [card_univ, hc, two_mul])
          · simp [hi, eq_sub_iff_add_eq, Ne.symm h0]
        · have he := half L hw hi (z.2 - address z.1.2 (c i))
          rw [hc] at he
          omega
      _ = M * w + E.card * w := by
        simp only [E, sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul,
          card_univ, Fintype.card_fin]
  refine ⟨total.trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right w small) _), ?_⟩
  intro good
  have empty : E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hz0, hc0⟩ := (mem_filter.mp hi).2
    obtain ⟨h0, he⟩ := vanishing f s hf z.1.1 hzero i hz0
    apply good
    refine mem_image.mpr ⟨((i, z.1.1.1), z.1.2), mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,
      mem_erase.mpr ⟨fun h => h0 ((congrArg f h).trans (map_zero f)), mem_univ _⟩⟩, mem_univ _⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl he.symm) rfl) hc0.symm
  simpa [empty] using total

end BinaryCover
