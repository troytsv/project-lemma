module

public import Lemma031.Class

@[expose] public section

open Finset
namespace Stars15.Envelope

namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h
variable {p q t A B C D : Edge} {x y d e : Site}

omit h in
theorem td (a : Tip F p A B x d) : d ∈ p := by rw [a.eq]; exact mem_insert_self _ _
omit h in
theorem tx (a : Tip F p A B x d) : x ∈ p := by rw [a.eq]; simp
omit h in
theorem ta (a : Tip F p A B x d) : A ⊆ p := by
  rw [a.eq]
  exact (subset_insert _ _).trans (subset_insert _ _)

theorem classify (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    (tt : t ∈ triples Q F) (dt : d ∉ t) :
    active F ∩ t = A ∨ active F ∩ t = B := by
  obtain ⟨z,hz⟩ := h.hit p (mem_sdiff.mp pe).1 t (mem_filter.mp tt).1
  obtain ⟨zp,zt⟩ := mem_inter.mp hz
  rw [a.eq] at zp
  rcases mem_insert.mp zp with rfl|zi
  · contradiction
  rcases mem_insert.mp zi with rfl|za
  · exact Or.inr (h.eqClass (h.classOf tt) a.b (mem_inter.mpr ⟨h.old a.b a.xb,zt⟩) a.xb)
  · exact Or.inl (h.eqClass (h.classOf tt) a.a (mem_inter.mpr ⟨h.old a.a za,zt⟩) za)

theorem avoid (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    {z : Site} (za : z ∈ active F) (zp : z ∈ p) :
    ∃ t ∈ triples Q F, d ∉ t ∧ z ∉ t := by
  by_contra! bad
  let pay (r : Edge) := (if d ∈ r then w r else 0) + (if z ∈ r then w r else 0)
  have payT (r : Edge) (rt : r ∈ triples Q F) : w r ≤ pay r := by
    unfold pay
    by_cases dr : d ∈ r
    · rw [ite_eq_left dr]; omega
    · rw [ite_eq_left (bad r rt dr)]; omega
  have up : ∑ r ∈ Q, pay r = 37 := by
    unfold pay
    rw [sum_add_distrib,←sum_filter,←sum_filter]
    change (∑ r ∈ star Q d, w r) + (∑ r ∈ star Q z, w r) = 37
    rw [h.loads,h.loads,ite_eq_right a.da,ite_eq_left za]
  have eq : (∑ r ∈ extra Q F, pay r) + (∑ r ∈ triples Q F, pay r) = 37 :=
    (sum_sdiff (show triples Q F ⊆ Q from filter_subset _ _)).trans up
  have ll := sum_le_sum payT
  rw [h.totals.1] at ll
  have ge : pay p ≤ ∑ r ∈ extra Q F, pay r := single_le_sum (fun _ _ => Nat.zero_le _) pe
  have pos := h.pos p (mem_sdiff.mp pe).1
  unfold pay at ge
  rw [ite_eq_left (td a),ite_eq_left zp] at ge
  unfold pay at eq ll
  omega

theorem both (pe : p ∈ extra Q F) (a : Tip F p A B x d) :
    (∃ t ∈ triples Q F, d ∉ t ∧ active F ∩ t = A) ∧
    (∃ t ∈ triples Q F, d ∉ t ∧ active F ∩ t = B) := by
  constructor
  · obtain ⟨r,rt,dr,xr⟩ := h.avoid pe a (h.old a.b a.xb) (tx a)
    exact ⟨r,rt,dr,(h.classify pe a rt dr).resolve_right fun eq =>
      xr (mem_inter.mp (eq.symm ▸ a.xb : x ∈ active F ∩ r)).2⟩
  · obtain ⟨y,ya⟩ := card_pos.mp (show 0 < A.card by rw [a.a.1]; decide)
    obtain ⟨r,rt,dr,yr⟩ := h.avoid pe a (h.old a.a ya) (ta a ya)
    exact ⟨r,rt,dr,(h.classify pe a rt dr).resolve_left fun eq =>
      yr (mem_inter.mp (eq.symm ▸ ya : y ∈ active F ∩ r)).2⟩

theorem same (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    (qe : q ∈ extra Q F) (b : Tip F q C D y d) : A ∪ B ⊆ C ∪ D := by
  obtain ⟨⟨r,rt,dr,er⟩,⟨u,ut,du,eu⟩⟩ := h.both pe a
  have f := h.classify qe b rt dr
  have g := h.classify qe b ut du
  rw [er] at f
  rw [eu] at g
  exact union_subset (f.elim (fun e => e ▸ subset_union_left) (fun e => e ▸ subset_union_right))
    (g.elim (fun e => e ▸ subset_union_left) (fun e => e ▸ subset_union_right))

theorem touch (pe : p ∈ extra Q F) (a : Tip F p A B x d)
    (qe : q ∈ extra Q F) (b : Tip F q C D y e) (ne : d ≠ e) :
    ((insert x A) ∩ (insert y C)).Nonempty := by
  obtain ⟨z,hz⟩ := h.hit p (mem_sdiff.mp pe).1 q (mem_sdiff.mp qe).1
  have za : z ∈ active F := by
    by_contra nz
    rw [a.eq,b.eq] at hz
    obtain ⟨zp,zq⟩ := mem_inter.mp hz
    have u := (mem_insert.mp zp).resolve_right fun l => nz (insert_subset (h.old a.b a.xb) (h.old a.a) l)
    have v := (mem_insert.mp zq).resolve_right fun l => nz (insert_subset (h.old b.b b.xb) (h.old b.a) l)
    exact ne (u.symm.trans v)
  rw [←h.cut a,←h.cut b]
  exact ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨za,(mem_inter.mp hz).1⟩,
    mem_inter.mpr ⟨za,(mem_inter.mp hz).2⟩⟩⟩

end Aff
end Stars15.Envelope
