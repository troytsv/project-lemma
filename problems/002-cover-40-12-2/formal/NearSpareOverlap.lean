import PencilCross

namespace CoverForty.PencilCross
open Finset

private theorem grid_star_two_three {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset (α × β)) (two : 2 ≤ A.card) (three : 3 ≤ B.card)
    (cross : ∀ x ∈ A, ∀ y ∈ B, x.1 = y.1 ∨ x.2 = y.2) :
    (∃ i, ∀ p ∈ A ∪ B, p.1 = i) ∨ (∃ j, ∀ p ∈ A ∪ B, p.2 = j) := by
  have internal (x) (hx : x ∈ A) (z) (hz : z ∈ A) : x.1 = z.1 ∨ x.2 = z.2 := by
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
  obtain ⟨x, hx, z, hz, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have sees (p) (hp : p ∈ A) (y) (hy : y ∈ A ∪ B) :
      p.1 = y.1 ∨ p.2 = y.2 :=
    (mem_union.mp hy).elim (internal p hp y) (cross p hp y)
  rcases internal x hx z hz with first | second
  · left
    refine ⟨x.1, fun y hy => ?_⟩
    rcases sees x hx y hy with e | e
    · exact e.symm
    · rcases sees z hz y hy with f | f
      · exact f.symm.trans first.symm
      · exact (ne (Prod.ext first (e.trans f.symm))).elim
  · right
    refine ⟨x.2, fun y hy => ?_⟩
    rcases sees x hx y hy with e | e
    · rcases sees z hz y hy with f | f
      · exact (ne (Prod.ext (e.trans f.symm) second)).elim
      · exact f.symm.trans second.symm
    · exact e.symm

/-- A pair of symbols on distinct rays covering at least ten light intersecting words
must cover at least `W.card - 8` words twice. -/
theorem two_symbols_overlap (W : Finset Word) (large : 10 ≤ W.card)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin 4, x i = y i)
    (light : ∀ (i : Fin 4) (v : Fin 3), (W.filter fun w => w i = v).card ≤ 7)
    (a b : Fin 3) (cover : ∀ w ∈ W, w 0 = a ∨ w 1 = b) :
    W.card ≤ 8 + (W.filter fun w => w 0 = a ∧ w 1 = b).card := by
  classical
  let A := W.filter (fun w => w 1 ≠ b)
  let B := W.filter (fun w => w 0 ≠ a)
  let D := W.filter (fun w => w 0 = a ∧ w 1 = b)
  let project (w : Word) : Fin 3 × Fin 3 := (w 2, w 3)
  have inA (x : Word) (hx : x ∈ A) : x ∈ W ∧ x 0 = a ∧ x 1 ≠ b := by
    obtain ⟨hW,hb⟩ := mem_filter.mp hx
    exact ⟨hW, (cover x hW).resolve_right hb, hb⟩
  have inB (x : Word) (hx : x ∈ B) : x ∈ W ∧ x 1 = b ∧ x 0 ≠ a := by
    obtain ⟨hW,ha⟩ := mem_filter.mp hx
    exact ⟨hW, (cover x hW).resolve_left ha, ha⟩
  have disjoint : Disjoint A B := disjoint_left.mpr (fun x hx hy => (inB x hy).2.2 (inA x hx).2.1)
  have partition : (A ∪ B).card + D.card = W.card := by
    have eq : W.filter (fun w => ¬(w 0 = a ∧ w 1 = b)) = A ∪ B := by
      ext w
      simp [A, B]
      tauto
    have h := card_filter_add_card_filter_not (s := W) (p := fun w => w 0 = a ∧ w 1 = b)
    rw [eq] at h
    change D.card + (A ∪ B).card = W.card at h
    omega
  have minA : 3 ≤ A.card := by
    have h := card_filter_add_card_filter_not (s := W) (p := fun w => w 1 = b)
    have l := light 1 b
    change _ + A.card = _ at h
    omega
  have minB : 3 ≤ B.card := by
    have h := card_filter_add_card_filter_not (s := W) (p := fun w => w 0 = a)
    have l := light 0 a
    change _ + B.card = _ at h
    omega
  have fibers (S : Finset Word) (f : Word → Fin 3) (excluded : Fin 3)
      (avoid : ∀ x ∈ S, f x ≠ excluded)
      (distinct : ∀ x ∈ S, ∀ y ∈ S, f x = f y → project x = project y → x = y) :
      S.card ≤ 2 * (S.image project).card := by
    have bound : S.card ≤ ((univ.erase excluded : Finset (Fin 3)) ×ˢ (S.image project)).card := by
      apply card_le_card_of_injOn (fun x => (f x, project x))
      · intro x hx
        exact mem_product.mpr ⟨mem_erase.mpr ⟨avoid x hx, mem_univ _⟩, mem_image_of_mem _ hx⟩
      · intro x hx y hy eq
        exact distinct x hx y hy (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    simpa using bound
  have fA := fibers A (fun w => w 1) b (fun x hx => (inA x hx).2.2) (by
    intro x hx y hy e f
    funext i
    fin_cases i
    · exact (inA x hx).2.1.trans (inA y hy).2.1.symm
    · exact e
    · exact congrArg Prod.fst f
    · exact congrArg Prod.snd f)
  have fB := fibers B (fun w => w 0) a (fun x hx => (inB x hx).2.2) (by
    intro x hx y hy e f
    funext i
    fin_cases i
    · exact e
    · exact (inB x hx).2.1.trans (inB y hy).2.1.symm
    · exact congrArg Prod.fst f
    · exact congrArg Prod.snd f)
  change W.card ≤ 8 + D.card
  by_contra! small
  have hsum : 9 ≤ A.card + B.card := by
    rw [card_union_of_disjoint disjoint] at partition
    omega
  have cross : ∀ p ∈ A.image project, ∀ q ∈ B.image project, p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hi⟩ := intersect x (inA x hx).1 y (inB y hy).1
    fin_cases i
    · exact ((inB y hy).2.2 (hi.symm.trans (inA x hx).2.1)).elim
    · exact ((inA x hx).2.2 (hi.trans (inB y hy).2.1)).elim
    · exact Or.inl hi
    · exact Or.inr hi
  have grid : (∃ i, ∀ p ∈ A.image project ∪ B.image project, p.1 = i) ∨
      (∃ j, ∀ p ∈ A.image project ∪ B.image project, p.2 = j) := by
    by_cases enough : 5 ≤ B.card
    · exact grid_star_two_three _ _ (by omega) (by omega) cross
    · rw [union_comm]
      exact grid_star_two_three _ _ (by omega) (by omega)
        (fun x hx y hy => (cross y hy x hx).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))
  have impossible_load (i : Fin 4) (v : Fin 3) (all : ∀ w ∈ A ∪ B, w i = v) : False := by
    have sub : A ∪ B ⊆ W.filter (fun w => w i = v) := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_union.mp hw).elim (fun h => (inA w h).1) (fun h => (inB w h).1), all w hw⟩
    have size := (card_le_card sub).trans (light i v)
    rw [card_union_of_disjoint disjoint] at size
    omega
  have both (w : Word) (hw : w ∈ A ∪ B) : project w ∈ A.image project ∪ B.image project :=
    (mem_union.mp hw).elim (fun h => mem_union_left _ (mem_image_of_mem _ h))
      (fun h => mem_union_right _ (mem_image_of_mem _ h))
  rcases grid with ⟨v, all⟩ | ⟨v, all⟩
  · exact impossible_load 2 v (fun w hw => all (project w) (both w hw))
  · exact impossible_load 3 v (fun w hw => all (project w) (both w hw))

theorem two_symbols_overlap_of_ne (W : Finset Word) (large : 10 ≤ W.card)
    (intersect : ∀ x ∈ W, ∀ y ∈ W, ∃ k : Fin 4, x k = y k)
    (light : ∀ (k : Fin 4) (v : Fin 3), (W.filter fun w => w k = v).card ≤ 7)
    {i j : Fin 4} (different : i ≠ j) (a b : Fin 3)
    (cover : ∀ w ∈ W, w i = a ∨ w j = b) :
    W.card ≤ 8 + (W.filter fun w => w i = a ∧ w j = b).card := by
  classical
  let e₀ := Equiv.swap (0 : Fin 4) i
  have h₀ : e₀ 0 = i := by simp [e₀]
  have hs : i ≠ e₀ 1 := by
    intro h
    exact (by decide : (0 : Fin 4) ≠ 1) (e₀.injective (h₀.trans h))
  let e := e₀.trans (Equiv.swap (e₀ 1) j)
  have hi : e 0 = i := by
    change Equiv.swap (e₀ 1) j (e₀ 0) = i
    rw [h₀, Equiv.swap_apply_of_ne_of_ne hs different]
  have hj : e 1 = j := by
    change Equiv.swap (e₀ 1) j (e₀ 1) = j
    simp
  let normalize : Word ↪ Word := ⟨fun w k => w (e k), fun x y h => by
    funext k
    simpa using congrFun h (e.symm k)⟩
  have app (w : Word) (k : Fin 4) : normalize w k = w (e k) := rfl
  have light' (k : Fin 4) (v : Fin 3) :
      ((W.map normalize).filter fun w => w k = v).card ≤ 7 := by
    rw [filter_map]
    simpa [app] using light (e k) v
  have covers' : ∀ w ∈ W.map normalize, w 0 = a ∨ w 1 = b := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    simpa [app, hi, hj] using cover x hx
  have meets' : ∀ x ∈ W.map normalize, ∀ y ∈ W.map normalize, ∃ k, x k = y k := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    obtain ⟨k, hk⟩ := intersect x' hx' y' hy'
    refine ⟨e.symm k, ?_⟩
    simpa [app] using hk
  have bound := two_symbols_overlap (W.map normalize) (by simpa using large) meets' light' a b covers'
  rw [filter_map] at bound
  simpa [app, hi, hj] using bound

#print axioms two_symbols_overlap_of_ne

end CoverForty.PencilCross
