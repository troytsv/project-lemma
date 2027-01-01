import ShiftLoads

/-! Which complete classes survive a prescribed number of losses? -/
namespace TriplePeriod.Classes

variable {α β X : Type} {m : ℕ} [DecidableEq α] [Fintype β]
  (e : β × Fin m ≃ α) (P : X → α → Prop)

def Whole (S : Finset α) : Finset β :=
  Finset.univ.filter (fun b => ∀ j, e (b,j) ∈ S)

def Test : Prop :=
  ∀ S : Finset α, (∀ x : X, ∃ s ∈ S, P x s) ↔ ∃ b : β, ∀ j, e (b,j) ∈ S

def Robust (S : Finset α) (h : ℕ) : Prop :=
  ∀ E : Finset α, E.card < h → ∀ x : X, ∃ s ∈ S, s ∉ E ∧ P x s

variable {e P}

theorem resilient (test : Test e P) (size : 0 < m) (S : Finset α) (h : ℕ) :
    Robust P S h ↔ h ≤ (Whole e S).card := by
  classical
  constructor
  · intro good
    by_contra! bad
    let E := (Whole e S).image (fun b => e (b, ⟨0, size⟩))
    have le : E.card < h := Finset.card_image_le.trans_lt bad
    have cov : ∀ x : X, ∃ s ∈ S \ E, P x s := by
      intro x
      obtain ⟨s, hs, ne, hit⟩ := good E le x
      exact ⟨s, Finset.mem_sdiff.mpr ⟨hs, ne⟩, hit⟩
    obtain ⟨b, hb⟩ := (test _).mp cov
    have full : b ∈ Whole e S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun j => (Finset.mem_sdiff.mp (hb j)).1⟩
    exact (Finset.mem_sdiff.mp (hb ⟨0,size⟩)).2 (Finset.mem_image.mpr ⟨b, full, rfl⟩)
  · intro bound E few x
    let L := E.image (fun s => (e.symm s).1)
    have low : L.card < (Whole e S).card :=
      Finset.card_image_le.trans_lt (few.trans_le bound)
    have exists_b : ∃ b ∈ Whole e S, b ∉ L := by
      by_contra! bad
      exact low.not_ge (Finset.card_le_card bad)
    obtain ⟨b, full, miss⟩ := exists_b
    have intact : ∀ j, e (b,j) ∈ S \ E := by
      intro j
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp full).2 j, ?_⟩
      intro hj
      exact miss (Finset.mem_image.mpr ⟨_, hj, by simp⟩)
    obtain ⟨s, hs, hit⟩ := (test _).mpr ⟨b, intact⟩ x
    exact ⟨s, (Finset.mem_sdiff.mp hs).1, (Finset.mem_sdiff.mp hs).2, hit⟩

omit [DecidableEq α] [Fintype β] in
theorem different (test : Test e P) (size : 2 ≤ m) :
    Function.Injective (fun s => {x : X | P x s}) := by
  classical
  intro s t eq
  obtain ⟨⟨b,i⟩, rfl⟩ := e.surjective s
  obtain ⟨⟨d,j⟩, rfl⟩ := e.surjective t
  by_contra ne
  let S := Finset.univ.image (fun k => e (b,k))
  let L := insert (e (d,j)) (S.erase (e (b,i)))
  have works : ∀ x : X, ∃ r ∈ L, P x r := by
    intro x
    obtain ⟨r, hr, hit⟩ := (test S).mpr
      ⟨b, fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩ x
    by_cases same : r = e (b,i)
    · subst r
      exact ⟨_, Finset.mem_insert_self _ _, (Set.ext_iff.mp eq x).mp hit⟩
    · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same, hr⟩), hit⟩
  obtain ⟨a, ha⟩ := (test L).mp works
  have other : ∃ k : Fin m, k ≠ j := by
    by_cases z : j.val = 0
    · exact ⟨⟨1,size⟩, fun h => by have := congrArg Fin.val h; exact (by decide : (1 : ℕ) ≠ 0) (this.trans z)⟩
    · exact ⟨⟨0,by omega⟩, fun h => z (congrArg Fin.val h.symm)⟩
  obtain ⟨k, hk⟩ := other
  have old : e (a,k) ∈ S := by
    rcases Finset.mem_insert.mp (ha k) with h | h
    · exact (hk (congrArg Prod.snd (e.injective h))).elim
    · exact (Finset.mem_erase.mp h).2
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp old
  have ab : b = a := congrArg Prod.fst (e.injective hl)
  subst a
  rcases Finset.mem_insert.mp (ha i) with h | h
  · exact ne h
  · exact (Finset.mem_erase.mp h).1 rfl

theorem expense (test : Test e P) (size : 0 < m) (h k : ℕ) :
    (∃ S : Finset α, S.card ≤ k ∧ Robust P S h) ↔ h ≤ Fintype.card β ∧ h * m ≤ k := by
  classical
  constructor
  · rintro ⟨S, cap, yes⟩
    have he := (resilient test size S h).mp yes
    let r := (Whole e S ×ˢ (Finset.univ : Finset (Fin m))).map e.toEmbedding
    have sub : r ⊆ S := by
      intro a ha
      obtain ⟨⟨b,j⟩, hb, rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2 j
    have cost : r.card ≤ k := (Finset.card_le_card sub).trans cap
    simp only [r, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at cost
    exact ⟨he.trans (Finset.card_le_univ _), (Nat.mul_le_mul_right _ he).trans cost⟩
  · rintro ⟨room, cap⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin h) ≤ Fintype.card β by rw [Fintype.card_fin]; exact room)
    let B := Finset.univ.map f
    have card : B.card = h := by
      rw [show B = Finset.univ.map f from rfl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let S := (B ×ˢ (Finset.univ : Finset (Fin m))).map e.toEmbedding
    have sub : B ⊆ Whole e S := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      exact Finset.mem_map.mpr ⟨(b,j), Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩
    refine ⟨S, ?_, (resilient test size S h).mpr (card ▸ Finset.card_le_card sub)⟩
    simpa only [S, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card] using cap

end TriplePeriod.Classes
