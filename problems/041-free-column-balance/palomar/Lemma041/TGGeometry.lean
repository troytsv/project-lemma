module

public import Lemma041.TGSpec

@[expose] public section

/-! Geometry of the endpoint sets. An active family may be empty or a singleton. -/

namespace TestGraph
open Finset

variable {V E : Type*} [Fintype V] {P : E → Finset V}

theorem endpoints (g : Good P) (e : E) :
    ∃ x y : V, x ≠ y ∧ x ∈ P e ∧ y ∈ P e ∧ ∀ z ∈ P e, z = x ∨ z = y := by
  classical
  obtain ⟨x, y, hne, he⟩ := card_eq_two.mp (g.two e)
  exact ⟨x, y, hne, by simp [he], by simp [he], fun z hz => by simpa [he] using hz⟩

theorem single_meet (g : Good P) {e f : E} (hne : e ≠ f) {x y : V}
    (xe : x ∈ P e) (xf : x ∈ P f) (ye : y ∈ P e) (yf : y ∈ P f) : x = y := by
  classical
  by_contra hxy
  have h (k : E) (hx : x ∈ P k) (hy : y ∈ P k) : ({x,y} : Finset V) = P k := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (singleton_subset_iff.mpr hy)
    · simp [g.two k, hxy]
  exact hne (g.inj ((h e xe ye).symm.trans (h f xf yf)))

theorem private_end (g : Good P) {e f : E} (hne : e ≠ f) :
    ∃ v, v ∈ P e ∧ v ∉ P f := by
  by_contra hn
  apply hne
  apply g.inj
  apply eq_of_subset_of_card_le
  · intro x hx
    exact Classical.byContradiction fun h => hn ⟨x, hx, h⟩
  · rw [g.two e, g.two f]

theorem outside (g : Good P) (e f : E) : ∃ v, v ∉ P e ∧ v ∉ P f := by
  classical
  have h : (P e ∪ P f).card < (univ : Finset V).card := by
    have hu := card_union_le (P e) (P f)
    rw [g.two e, g.two f] at hu
    rw [card_univ]
    exact lt_of_le_of_lt hu (lt_of_lt_of_le (by decide : 2 + 2 < 5) g.many)
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨v, fun he => hv (mem_union_left _ he), fun hf => hv (mem_union_right _ hf)⟩

theorem another (g : Good P) (x : V) (e : E) : ∃ f, f ≠ e ∧ x ∈ P f := by
  obtain ⟨f, k, hfk, hf, hk⟩ := g.degree x
  by_cases h : f = e
  · subst e
    exact ⟨k, Ne.symm hfk, hk⟩
  · exact ⟨f, h, hf⟩

theorem apart (g : Good P) (e : E) : ∃ f, f ≠ e ∧ Disjoint (P e) (P f) := by
  obtain ⟨x, y, hxy, xe, ye, ends⟩ := endpoints g e
  obtain ⟨f, hfe, xf⟩ := another g x e
  obtain ⟨z, zf, zn⟩ := private_end g hfe
  obtain ⟨k, hkf, zk⟩ := another g z f
  have hzx : z ≠ x := fun h => zn (h.symm ▸ xe)
  have hyz : y ≠ z := fun h => zn (h ▸ ye)
  refine ⟨k, fun h => zn (h ▸ zk), disjoint_left.mpr ?_⟩
  intro v ve vk
  rcases ends v ve with h | h
  · subst v
    exact hzx (single_meet g hkf zk zf vk xf)
  · subst v
    exact g.noTri x y z hxy hyz hzx ⟨e, xe, ye⟩ ⟨k, vk, zk⟩ ⟨f, zf, xf⟩

theorem common_center (g : Good P) {r : Row E} (hr : Legal P r) :
    ∃ x : V, ∀ e, r (some e) = true → x ∈ P e := by
  classical
  by_cases ha : ∃ e, r (some e) = true
  · obtain ⟨e, he⟩ := ha
    obtain ⟨x, y, hxy, xe, ye, ends⟩ := endpoints g e
    by_contra hn
    have misses (v : V) (ve : v ∈ P e) :
        ∃ f, r (some f) = true ∧ v ∉ P f ∧ ∃ w, w ∈ P e ∧ w ∈ P f := by
      have bad : ¬ ∀ f, r (some f) = true → v ∈ P f := fun h => hn ⟨v, h⟩
      obtain ⟨f, hf⟩ := not_forall.mp bad
      have af : r (some f) = true := Classical.byContradiction fun h => hf fun a => (h a).elim
      have vf : v ∉ P f := fun h => hf (fun _ => h)
      exact ⟨f, af, vf, hr e f (fun h => vf (h ▸ ve)) he af⟩
    obtain ⟨f, hf, xn, w, we, wf⟩ := misses x xe
    obtain ⟨k, hk, yn, u, ue, uk⟩ := misses y ye
    have yf : y ∈ P f := ((ends w we).resolve_left (fun h => xn (h ▸ wf))) ▸ wf
    have xk : x ∈ P k := ((ends u ue).resolve_right (fun h => yn (h ▸ uk))) ▸ uk
    obtain ⟨z, zf, zk⟩ := hr f k (fun h => yn (h ▸ yf)) hf hk
    exact g.noTri x y z hxy (fun h => yn (h.symm ▸ zk)) (fun h => xn (h ▸ zf))
      ⟨e, xe, ye⟩ ⟨f, yf, zf⟩ ⟨k, zk, xk⟩
  · have hun : 0 < (univ : Finset V).card := by
      rw [card_univ]
      exact lt_of_lt_of_le (by decide : 0 < 5) g.many
    obtain ⟨x, _⟩ := card_pos.mp hun
    exact ⟨x, fun e he => (ha ⟨e, he⟩).elim⟩

end TestGraph
