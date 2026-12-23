module

public import Lemma031.Extra

@[expose] public section

open Finset
namespace Stars15.Envelope
namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

variable {p q A B C D : Edge} {x y d e : Site}

theorem slots (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    (qe : q ∈ extra Q F) (b : Tip F q C D y e) :
    (A ∪ B ∪ (C ∪ D)).card ≤ 9 := by
  have ab := card_union_le A B
  have cd := card_union_le C D
  rw [a.a.1,a.b.1] at ab
  rw [b.a.1,b.b.1] at cd
  by_cases eq : d = e
  · subst e
    rw [union_eq_right.mpr (h.same pe a qe b)]
    omega
  obtain ⟨z,hz⟩ := h.touch pe a qe b eq
  obtain ⟨zl,zr⟩ := mem_inter.mp hz
  have za : z ∈ active F := insert_subset (h.old a.b a.xb) (h.old a.a) zl
  obtain ⟨t,tt,zt⟩ := h.through za
  have u := h.classOf tt
  have zt' := mem_inter.mpr ⟨za,zt⟩
  have left : active F ∩ t ⊆ A ∪ B := by
    rcases mem_insert.mp zl with rfl|zA
    · rw [h.eqClass u a.b zt' a.xb]; exact subset_union_right
    · rw [h.eqClass u a.a zt' zA]; exact subset_union_left
  have right : active F ∩ t ⊆ C ∪ D := by
    rcases mem_insert.mp zr with rfl|zC
    · rw [h.eqClass u b.b zt' b.xb]; exact subset_union_right
    · rw [h.eqClass u b.a zt' zC]; exact subset_union_left
  have v := card_le_card (subset_inter left right)
  rw [u.1] at v
  have := card_union_add_card_inter (A ∪ B) (C ∪ D)
  omega

variable {f : Edge → Site} (choose : ∀ r ∈ extra Q F, ∃ U V j, Tip F r U V (f r) j)
include choose

theorem twoPairs (pe : p ∈ extra Q F) (a : Tip F p A B (f p) d)
    (qe : q ∈ extra Q F) (b : Tip F q C D (f q) e) (ne : B ≠ D)
    {r E H : Edge} {j : Site} (re : r ∈ extra Q F) (c : Tip F r E H (f r) j) :
    E ∪ H ⊆ A ∪ B ∪ (C ∪ D) := by
  have dis := (h.rows.parallel h.cap a.b.1 a.b.2 b.b.1 b.b.2).resolve_left ne
  have eq := eq_of_subset_of_card_le (union_subset (h.image choose pe a) (h.image choose qe b))
    (by rw [card_union_of_disjoint dis,a.b.1,b.b.1]; exact h.small (f := f))
  have m := h.image choose re c c.xb
  rw [←eq] at m
  rcases mem_union.mp m with l|k
  · have := h.eqClass c.b a.b c.xb l
    subst H
    rw [h.fixed choose re c pe a]
    exact subset_union_left
  · have := h.eqClass c.b b.b c.xb k
    subst H
    rw [h.fixed choose re c qe b]
    exact subset_union_right

end Aff
end Stars15.Envelope
