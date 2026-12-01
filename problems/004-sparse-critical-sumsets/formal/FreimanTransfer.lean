import Problem004

namespace SparseCritical

/-- An integer model preserving and reflecting equality of three-term sums on B. -/
def IntegerFreimanThree {G : Type*} [AddCommGroup G] (B : Finset G) : Prop :=
  ∃ f : G → ℤ, Set.InjOn f (B : Set G) ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, ∀ e ∈ B, ∀ j ∈ B,
      a + b + c = d + e + j ↔ f a + f b + f c = f d + f e + f j

private theorem card_image_le_of_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    [Nonempty γ] (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  have preimage : ∀ b ∈ s.image f, ∃ a, a ∈ s ∧ f a = b :=
    fun _ hb => Finset.mem_image.mp hb
  let lift (b : β) : γ :=
    if hb : b ∈ s.image f then g (Classical.choose (preimage b hb)) else Classical.choice inferInstance
  apply Finset.card_le_card_of_surjOn lift
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  have hb : f a ∈ s.image f := Finset.mem_image_of_mem f ha
  refine ⟨f a, hb, ?_⟩
  have hw := Classical.choose_spec (preimage (f a) hb)
  simpa only [lift, dite_eq_left hb] using h _ hw.1 _ ha hw.2

private theorem mem_reflected_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {z : G} :
    z ∈ SparseSpec.reflected B ↔ ∃ a ∈ B, ∃ b ∈ B, a + a - b = z := by
  simp [SparseSpec.reflected, Prod.exists, and_assoc, exists_and_left]

/-- The integer 3|B| bound transfers through any order-three Freiman model. -/
theorem reflection_expansion_of_integerFreimanThree {G : Type*} [AddCommGroup G]
    [DecidableEq G] (B : Finset G) (hn : 5 ≤ B.card)
    (hfree : SparseSpec.progressionFree B) (hmodel : IntegerFreimanThree B) :
    3 * B.card ≤ (SparseSpec.reflected B).card := by
  classical
  obtain ⟨f, hinj, hthree⟩ := hmodel
  let X := B.image f
  have hcard : X.card = B.card := Finset.card_image_of_injOn hinj
  have hX : SparseSpec.progressionFree X := by
    intro a ha d hb hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, ez⟩ := Finset.mem_image.mp hc
    have he : f x + f z + f x = f y + f y + f x := by omega
    have midpoint := (hthree x hx z hz x hx y hy y hy x hx).2 he
    have hz' : x + (y - x) + (y - x) = z := by
      have midpoint' := add_right_cancel midpoint
      calc
        _ = (y + y) - x := by abel
        _ = (x + z) - x := by rw [midpoint']
        _ = z := by abel
    have hy' : x + (y - x) = y := by abel
    have hzero := hfree x hx (y - x) (hy'.symm ▸ hy) (hz'.symm ▸ hz)
    have hxy := sub_eq_zero.mp hzero
    rw [hxy] at ey
    omega
  let reflect (q : G × G) := q.1 + q.1 - q.2
  let reflectImage (q : G × G) := f q.1 + f q.1 - f q.2
  have hImage : (B ×ˢ B).image reflectImage = SparseSpec.reflected X := by
    ext w
    rw [mem_reflected_iff]
    constructor
    · intro hw
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hTransport : (SparseSpec.reflected X).card ≤ (SparseSpec.reflected B).card := by
    rw [← hImage]
    change _ ≤ ((B ×ˢ B).image reflect).card
    apply card_image_le_of_fibers
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    change a + a - b = c + c - d at he
    change f a + f a - f b = f c + f c - f d
    have hsum : a + a + d = c + c + b := by rw [← sub_add_cancel (a + a) b, he]; abel
    have hsum' := (hthree a ha a ha d hd c hc c hc b hb).1 hsum
    omega
  have hLower := integer_reflection_expansion X (hcard.symm ▸ hn) hX
  exact (hcard ▸ hLower).trans hTransport

/-- The reflection transfer specialized to the cyclic groups in the manuscript. -/
theorem prime_reflection_expansion_of_integerFreimanThree {p : ℕ} (B : Finset (ZMod p))
    (hn : 5 ≤ B.card) (hfree : SparseSpec.progressionFree B) (hmodel : IntegerFreimanThree B) :
    3 * B.card ≤ (SparseSpec.reflected B).card :=
  reflection_expansion_of_integerFreimanThree B hn hfree hmodel

/-- An order-three model excludes the Li–Long–Liang endpoint for this pair. -/
theorem excluded_top_endpoint_of_integerFreimanThree {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (hn : 5 ≤ B.card) (hmodel : IntegerFreimanThree B)
    (hr : A.card + 2 * B.card ≤ p + 1)
    (hc : (SparseSpec.restricted A B).card = A.card + B.card - 2) :
    (SparseSpec.sums A B).card ≠ p - 1 := by
  intro ht
  have ordinary : SparseSpec.sums A B = ordinarySum A B := by
    ext z
    simp [SparseSpec.sums, ordinarySum]
    grind
  have restricted : SparseSpec.restricted A B = restrictedSum A B := by
    ext z
    simp [SparseSpec.restricted, restrictedSum]
    grind
  rw [ordinary] at ht
  rw [restricted] at hc
  obtain ⟨hf, hu⟩ := top_structure A B hn hc hr ht
  have hfree : SparseSpec.progressionFree B := by
    intro a ha d hb hc'
    have he : a + (a + d + d) = (a + d) + (a + d) := by abel
    have hab := hf a ha (a + d) hb (a + d + d) hc' he
    exact add_left_cancel (show a + d = a + 0 by simpa using hab.symm)
  have reflected : SparseSpec.reflected B = fullReflections B := by
    ext z
    simp [SparseSpec.reflected, fullReflections]
    grind
  rw [← reflected] at hu
  exact (Nat.not_lt_of_ge (reflection_expansion_of_integerFreimanThree B hn hfree hmodel)) hu

/-- An order-two model can discard a genuine reflection collision, even on five points. -/
theorem order_two_can_lose_reflection_collision :
    ∃ (x : Fin 5 → ZMod 53) (f : Fin 5 → ℤ),
      Function.Injective x ∧ Function.Injective f ∧
      (∀ a b c d, x a + x b = x c + x d ↔ f a + f b = f c + f d) ∧
      x 0 + x 0 - x 1 = x 1 + x 1 - x 2 ∧
      f 0 + f 0 - f 1 ≠ f 1 + f 1 - f 2 := by
  refine ⟨![0, 1, 3, 10, 24], ![0, 1, 4, 10, 24], ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ a b : Fin 5, _ = _ → a = b
    decide
  · change ∀ a b : Fin 5, _ = _ → a = b
    decide
  · decide
  · decide
  · decide

end SparseCritical

#print axioms SparseCritical.reflection_expansion_of_integerFreimanThree
#print axioms SparseCritical.excluded_top_endpoint_of_integerFreimanThree
#print axioms SparseCritical.order_two_can_lose_reflection_collision
