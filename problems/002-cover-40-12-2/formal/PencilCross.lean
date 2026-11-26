import Mathlib.Tactic

/-! A two-symbol obstruction for intersecting ternary words. -/
namespace CoverForty.PencilCross
open Finset

private theorem grid_internal {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset (α × β)) (large : 3 ≤ B.card)
    (cross : ∀ x ∈ A, ∀ y ∈ B, x.1 = y.1 ∨ x.2 = y.2) :
    ∀ x ∈ A, ∀ z ∈ A, x.1 = z.1 ∨ x.2 = z.2 := by
  intro x hx z hz
  by_contra! bad
  have sub : B ⊆ {(x.1, z.2), (z.1, x.2)} := by
    intro y hy
    rcases cross x hx y hy with e | e <;> rcases cross z hz y hy with f | f
    · exact (bad.1 (e.trans f.symm)).elim
    · exact mem_insert.mpr (Or.inl (Prod.ext e.symm f.symm))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext f.symm e.symm)))
    · exact (bad.2 (e.trans f.symm)).elim
  have h := (card_le_card sub).trans card_le_two
  omega

/-- Two cross-intersecting grid sets of size at least three lie on a common row or column. -/
theorem grid_star {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset (α × β)) (largeA : 3 ≤ A.card) (largeB : 3 ≤ B.card)
    (cross : ∀ x ∈ A, ∀ y ∈ B, x.1 = y.1 ∨ x.2 = y.2) :
    (∃ i, ∀ p ∈ A ∪ B, p.1 = i) ∨ (∃ j, ∀ p ∈ A ∪ B, p.2 = j) := by
  have internal := grid_internal A B largeB cross
  obtain ⟨x, hx, z, hz, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have sees (y : α × β) (hy : y ∈ A ∪ B) (p : α × β) (hp : p ∈ A) :
      p.1 = y.1 ∨ p.2 = y.2 := by
    rcases mem_union.mp hy with h | h
    · exact internal p hp y h
    · exact cross p hp y h
  rcases internal x hx z hz with first | second
  · left
    refine ⟨x.1, fun y hy => ?_⟩
    rcases sees y hy x hx with e | e
    · exact e.symm
    · rcases sees y hy z hz with f | f
      · exact f.symm.trans first.symm
      · exact (ne (Prod.ext first (e.trans f.symm))).elim
  · right
    refine ⟨x.2, fun y hy => ?_⟩
    rcases sees y hy x hx with e | e
    · rcases sees y hy z hz with f | f
      · exact (ne (Prod.ext (e.trans f.symm) second)).elim
      · exact f.symm.trans second.symm
    · exact e.symm

abbrev Word := Fin 4 → Fin 3

private def last (w : Word) : Fin 3 × Fin 3 := (w 2, w 3)

private theorem many_projections (A : Finset Word) (large : 5 ≤ A.card)
    (f : Word → Fin 3) (excluded : Fin 3) (avoid : ∀ x ∈ A, f x ≠ excluded)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, f x = f y → last x = last y → x = y) :
    3 ≤ (A.image last).card := by
  classical
  have bound : A.card ≤ ((univ.erase excluded : Finset (Fin 3)) ×ˢ (A.image last)).card := by
    apply card_le_card_of_injOn (fun x => (f x, last x))
    · intro x hx
      exact mem_product.mpr ⟨mem_erase.mpr ⟨avoid x hx, mem_univ _⟩, mem_image_of_mem _ hx⟩
    · intro x hx y hy eq
      exact distinct x hx y hy (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [card_product, card_erase_of_mem (mem_univ excluded), card_univ, Fintype.card_fin] at bound
  omega

/-- Twelve distinct intersecting ternary words with symbol loads at most seven
cannot all use either a prescribed symbol in column zero or one in column one. -/
theorem two_symbols_impossible (W : Finset Word) (large : 12 ≤ W.card)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin 4, x i = y i)
    (light : ∀ (i : Fin 4) (v : Fin 3), (W.filter fun w => w i = v).card ≤ 7)
    (a b : Fin 3) (cover : ∀ w ∈ W, w 0 = a ∨ w 1 = b) : False := by
  classical
  let A := W.filter (fun w => w 1 ≠ b)
  let B := W.filter (fun w => w 0 ≠ a)
  have largeA : 5 ≤ A.card := by
    have h := card_filter_add_card_filter_not (s := W) (p := fun w => w 1 = b)
    have l := light 1 b
    change _ + A.card = _ at h
    omega
  have largeB : 5 ≤ B.card := by
    have h := card_filter_add_card_filter_not (s := W) (p := fun w => w 0 = a)
    have l := light 0 a
    change _ + B.card = _ at h
    omega
  have inA (x : Word) (hx : x ∈ A) : x ∈ W ∧ x 0 = a ∧ x 1 ≠ b := by
    obtain ⟨hW,hb⟩ := mem_filter.mp hx
    exact ⟨hW, (cover x hW).resolve_right hb, hb⟩
  have inB (x : Word) (hx : x ∈ B) : x ∈ W ∧ x 1 = b ∧ x 0 ≠ a := by
    obtain ⟨hW,ha⟩ := mem_filter.mp hx
    exact ⟨hW, (cover x hW).resolve_left ha, ha⟩
  have projA := many_projections A largeA (fun w => w 1) b (fun x hx => (inA x hx).2.2)
  have projB := many_projections B largeB (fun w => w 0) a (fun x hx => (inB x hx).2.2)
  have fA : 3 ≤ (A.image last).card := by
    apply projA
    intro x hx y hy e f
    funext i
    fin_cases i
    · exact (inA x hx).2.1.trans (inA y hy).2.1.symm
    · exact e
    · exact congrArg Prod.fst f
    · exact congrArg Prod.snd f
  have fB : 3 ≤ (B.image last).card := by
    apply projB
    intro x hx y hy e f
    funext i
    fin_cases i
    · exact e
    · exact (inB x hx).2.1.trans (inB y hy).2.1.symm
    · exact congrArg Prod.fst f
    · exact congrArg Prod.snd f
  have grid := grid_star (A.image last) (B.image last) fA fB (by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hi⟩ := intersect x (inA x hx).1 y (inB y hy).1
    fin_cases i
    · exact ((inB y hy).2.2 (hi.symm.trans (inA x hx).2.1)).elim
    · exact ((inA x hx).2.2 (hi.trans (inB y hy).2.1)).elim
    · exact Or.inl hi
    · exact Or.inr hi)
  have disjoint : Disjoint A B := disjoint_left.mpr (fun x hx hy => (inB x hy).2.2 (inA x hx).2.1)
  have impossible_load (i : Fin 4) (v : Fin 3) (all : ∀ w ∈ A ∪ B, w i = v) : False := by
    have sub : A ∪ B ⊆ W.filter (fun w => w i = v) := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_union.mp hw).elim (fun h => (inA w h).1) (fun h => (inB w h).1), all w hw⟩
    have size := (card_le_card sub).trans (light i v)
    rw [card_union_of_disjoint disjoint] at size
    omega
  rcases grid with ⟨v, all⟩ | ⟨v, all⟩
  · exact impossible_load 2 v (fun w hw => all (last w) ((mem_union.mp hw).elim
      (fun h => mem_union_left _ (mem_image_of_mem _ h)) (fun h => mem_union_right _ (mem_image_of_mem _ h))))
  · exact impossible_load 3 v (fun w hw => all (last w) ((mem_union.mp hw).elim
      (fun h => mem_union_left _ (mem_image_of_mem _ h)) (fun h => mem_union_right _ (mem_image_of_mem _ h))))

/-- The two covered columns can be any two distinct rays. -/
theorem two_symbols_impossible_of_ne (W : Finset Word) (large : 12 ≤ W.card)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ k : Fin 4, x k = y k)
    (light : ∀ (k : Fin 4) (v : Fin 3), (W.filter fun w => w k = v).card ≤ 7)
    {i j : Fin 4} (different : i ≠ j) (a b : Fin 3)
    (cover : ∀ w ∈ W, w i = a ∨ w j = b) : False := by
  classical
  let e₀ := Equiv.swap (0 : Fin 4) i
  have e₀zero : e₀ 0 = i := by simp [e₀]
  have e₀sep : i ≠ e₀ 1 := by
    intro h
    have eq := e₀.injective (e₀zero.trans h)
    exact (by decide : (0 : Fin 4) ≠ 1) eq
  let e := e₀.trans (Equiv.swap (e₀ 1) j)
  have ezero : e 0 = i := by
    change Equiv.swap (e₀ 1) j (e₀ 0) = i
    rw [e₀zero, Equiv.swap_apply_of_ne_of_ne e₀sep different]
  have eone : e 1 = j := by simp [e]
  let normalize : Word ↪ Word := ⟨fun w k => w (e k), fun x y h => by
    funext k
    simpa using congrFun h (e.symm k)⟩
  refine two_symbols_impossible (W.map normalize) (by simpa using large) ?_ ?_ a b ?_
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    obtain ⟨k, hk⟩ := intersect x' hx' y' hy'
    refine ⟨e.symm k, ?_⟩
    change x' (e (e.symm k)) = y' (e (e.symm k))
    simpa using hk
  · intro k v
    have sub : ((W.map normalize).filter fun w => w k = v) ⊆
        (W.filter fun w => w (e k) = v).map normalize := by
      intro w hw
      obtain ⟨hmap, heq⟩ := mem_filter.mp hw
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hmap
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, heq⟩, rfl⟩
    exact (card_le_card sub).trans (by simpa using light (e k) v)
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    change x (e 0) = a ∨ x (e 1) = b
    simpa [ezero, eone] using cover x hx

/-- At most eight pairwise-agreeing words can use only two prescribed symbols per ray. -/
theorem binary_alphabet_bound (W : Finset Word)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ k : Fin 4, x k = y k)
    (allowed : Fin 4 → Finset (Fin 3)) (two : ∀ k, (allowed k).card = 2)
    (uses : ∀ w ∈ W, ∀ k, w k ∈ allowed k) : W.card ≤ 8 := by
  classical
  have labels (k : Fin 4) : ∃ a b : Fin 3, a ≠ b ∧ allowed k = {a,b} := by
    obtain ⟨a, b, sep, eq⟩ := card_eq_two.mp (two k)
    exact ⟨a,b,sep,eq⟩
  choose a b sep eq using labels
  let flip : Word ↪ Word := ⟨fun w k => Equiv.swap (a k) (b k) (w k), fun x y h => by
    funext k
    exact (Equiv.swap (a k) (b k)).injective (congrFun h k)⟩
  have flipped (w : Word) (hw : w ∈ W) (k : Fin 4) :
      flip w k ∈ allowed k ∧ w k ≠ flip w k := by
    have h := uses w hw k
    rw [eq] at h ⊢
    change Equiv.swap (a k) (b k) (w k) ∈ {a k, b k} ∧ w k ≠ Equiv.swap (a k) (b k) (w k)
    rcases mem_insert.mp h with first | second
    · simp [first, sep k]
    · have second' := mem_singleton.mp second
      simp [second', Ne.symm (sep k)]
  have disjoint : Disjoint W (W.map flip) := disjoint_left.mpr (by
    intro w hw hm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hm
    obtain ⟨k, equal⟩ := intersect x hx (flip x) hw
    exact (flipped x hx k).2 equal)
  have sub : W ∪ W.map flip ⊆ Fintype.piFinset allowed := by
    intro w hw
    apply Fintype.mem_piFinset.mpr
    rcases mem_union.mp hw with h | h
    · exact uses w h
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      exact fun k => (flipped x hx k).1
  have bound := card_le_card sub
  rw [card_union_of_disjoint disjoint, card_map, Fintype.card_piFinset] at bound
  have n : ∏ k : Fin 4, (allowed k).card = 16 := by simp [two]
  omega

/-- An intersecting light family of twelve words cannot meet all four center pairs
when each ray carries two of their incidences. -/
theorem center_pairs_impossible (W : Finset Word) (large : 12 ≤ W.card)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ k : Fin 4, x k = y k)
    (light : ∀ (k : Fin 4) (v : Fin 3), (W.filter fun w => w k = v).card ≤ 7)
    (center : Fin 4 → Finset (Fin 4 × Fin 3)) (two : ∀ c, (center c).card = 2)
    (mass : ∀ k, ∑ c : Fin 4, ((center c).filter fun p => p.1 = k).card = 2)
    (hit : ∀ c, ∀ w ∈ W, ∃ p ∈ center c, w p.1 = p.2) : False := by
  classical
  have shape (c : Fin 4) : ∃ i a b, a ≠ b ∧ center c = {(i,a),(i,b)} := by
    obtain ⟨⟨i,a⟩,⟨j,b⟩,sep,eq⟩ := card_eq_two.mp (two c)
    have cover (w : Word) (hw : w ∈ W) : w i = a ∨ w j = b := by
      obtain ⟨p,hp,hw⟩ := hit c w hw
      rw [eq] at hp
      rcases mem_insert.mp hp with rfl | h
      · exact Or.inl hw
      · obtain rfl := mem_singleton.mp h
        exact Or.inr hw
    by_cases h : i = j
    · subst j
      exact ⟨i,a,b,fun e => sep (Prod.ext rfl e),eq⟩
    · exact (two_symbols_impossible_of_ne W large intersect light h a b cover).elim
  have present (k : Fin 4) : ∃ a b, a ≠ b ∧ ∀ w ∈ W, w k = a ∨ w k = b := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 4, ((center c).filter fun p => p.1 = k).Nonempty := by
      by_contra! missing
      have zeros (c : Fin 4) : ((center c).filter fun p => p.1 = k).card = 0 :=
        card_eq_zero.mpr (missing c)
      simpa [zeros] using mass k
    obtain ⟨i,a,b,sep,eq⟩ := shape c
    obtain ⟨p,hp⟩ := hc
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    rw [eq] at hp
    have ik : i = k := by
      rcases mem_insert.mp hp with rfl | h
      · exact hk
      · obtain rfl := mem_singleton.mp h
        exact hk
    refine ⟨a,b,sep,fun w hw => ?_⟩
    rw [← ik]
    obtain ⟨p,hp,hw⟩ := hit c w hw
    rw [eq] at hp
    rcases mem_insert.mp hp with rfl | h
    · exact Or.inl hw
    · obtain rfl := mem_singleton.mp h
      exact Or.inr hw
  choose a b sep uses using present
  have bound := binary_alphabet_bound W intersect (fun k => {a k, b k})
    (fun k => card_pair (sep k)) (fun w hw k => by simpa using uses k w hw)
  omega

#print axioms two_symbols_impossible
#print axioms center_pairs_impossible
end CoverForty.PencilCross
