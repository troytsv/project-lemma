module

public import Lemma031.Width

@[expose] public section

open Finset
namespace Stars15.Envelope

namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h
variable {p q t A B C D : Edge} {x y d e : Site}

theorem notin (a : Tip F p A B x d) {z : Site} (zb : z ∈ B) : z ∉ A := by
  intro za
  have eq := h.eqClass a.b a.a zb za
  exact a.xa (eq ▸ a.xb)

theorem aligned (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    (qe : q ∈ extra Q F) (b : Tip F q C B y e) (ne : x ≠ y) : A = C := by
  by_cases eq : d = e
  · subst e
    obtain ⟨z,za⟩ := card_pos.mp (show 0 < A.card by rw [a.a.1]; decide)
    have f := h.same pe a qe b (mem_union_left B za)
    exact h.eqClass a.a b.a za ((mem_union.mp f).resolve_right (fun zb => h.notin a zb za))
  obtain ⟨z,hz⟩ := h.touch pe a qe b eq
  obtain ⟨l,r⟩ := mem_inter.mp hz
  rcases mem_insert.mp l with l|l
  · subst z
    exact False.elim (h.notin b a.xb ((mem_insert.mp r).resolve_left ne))
  · exact h.eqClass a.a b.a l ((mem_insert.mp r).resolve_left fun eq =>
      h.notin a b.xb (eq ▸ l))

theorem balance (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    {z : Site} (zb : z ∈ B) (nz : z ≠ x) :
    ∃ r ∈ extra Q F, z ∈ r ∧ x ∉ r := by
  have za := h.old a.b zb
  have xa := h.old a.b a.xb
  have np : z ∉ p := by
    intro zp
    have mem := (h.cut a) ▸ (mem_inter.mpr ⟨za,zp⟩ : z ∈ active F ∩ p)
    exact h.notin a zb ((mem_insert.mp mem).resolve_left nz)
  by_contra! bad
  have sub : star Q z ⊆ star Q x := by
    intro r hr
    obtain ⟨rq,zr⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨rq,?_⟩
    by_cases rt : r ∈ triples Q F
    · have eq := h.eqClass a.b (h.classOf rt) zb (mem_inter.mpr ⟨za,zr⟩)
      exact (mem_inter.mp (eq ▸ a.xb : x ∈ active F ∩ r)).2
    exact bad r (mem_sdiff.mpr ⟨rq,rt⟩) zr
  have sm : insert p (star Q z) ⊆ star Q x :=
    insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp pe).1,tx a⟩) sub
  have c : ∑ r ∈ insert p (star Q z), w r ≤ ∑ r ∈ star Q x, w r := sum_le_sum_of_subset sm
  have mp : p ∉ star Q z := fun hp => np (mem_filter.mp hp).2
  rw [sum_insert mp,h.loads,h.loads,
    ite_eq_left za,ite_eq_left xa] at c
  have := h.pos p (mem_sdiff.mp pe).1
  omega

theorem chooseTips : ∃ f : Edge → Site,
    ∀ p ∈ extra Q F, ∃ A B d, Tip F p A B (f p) d := by
  classical
  have c (r : Edge) : ∃ x : Site, r ∈ extra Q F → ∃ A B d, Tip F r A B x d := by
    by_cases re : r ∈ extra Q F
    · obtain ⟨U,V,i,j,t⟩ := h.shape re
      exact ⟨i,fun _ => ⟨U,V,j,t⟩⟩
    exact ⟨0,fun e => False.elim (re e)⟩
  exact ⟨fun r => (c r).choose, fun r => (c r).choose_spec⟩

variable {f : Edge → Site} (choice : ∀ r ∈ extra Q F, ∃ U V j, Tip F r U V (f r) j)
include choice

theorem image (pe : p ∈ extra Q F) (a : Tip F p A B (f p) d) :
    B ⊆ (extra Q F).image f := by
  intro z zb
  by_cases nz : z = f p
  · exact mem_image.mpr ⟨p,pe,nz.symm⟩
  obtain ⟨r,re,zr,nr⟩ := h.balance pe a zb nz
  obtain ⟨U,V,j,b⟩ := choice r re
  have m : z ∈ insert (f r) U := by rw [←h.cut b]; exact mem_inter.mpr ⟨h.old a.b zb,zr⟩
  refine mem_image.mpr ⟨r,re,?_⟩
  exact ((mem_insert.mp m).resolve_right fun zu =>
    nr (ta b ((h.eqClass a.b b.a zb zu) ▸ a.xb))).symm

theorem fixed (pe : p ∈ extra Q F) (a : Tip F p A B (f p) d)
    (qe : q ∈ extra Q F) (b : Tip F q C B (f q) e) : A = C := by
  by_cases eq : f p = f q
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (B.erase (f p)).card by
      rw [card_erase_of_mem a.xb,a.b.1]; decide)
    obtain ⟨ne,zb⟩ := mem_erase.mp hz
    obtain ⟨r,re,rz⟩ := mem_image.mp (h.image choice pe a zb)
    obtain ⟨U,V,j,c⟩ := choice r re
    have same := h.eqClass c.b a.b c.xb (rz.symm ▸ zb)
    subst V
    exact (h.aligned pe a re c (by rw [rz]; exact ne.symm)).trans
      (h.aligned re c qe b (by rw [rz,←eq]; exact ne))
  exact h.aligned pe a qe b eq

omit choice in
theorem small : ((extra Q F).image f).card ≤ 6 := by
  have b := sum_le_sum (s := extra Q F) (fun r hr => show 1 ≤ w r from
    h.pos r (mem_sdiff.mp hr).1)
  rw [sum_const,smul_eq_mul,mul_one,h.totals.2] at b
  exact card_image_le.trans b

end Aff
end Stars15.Envelope
