import Simple47
import MoreScalars47

open Finset
namespace Stars15.Wide

/-- Each simple graph fails the weight constraints when every quint
has a private site among the quints. -/
theorem exposed47 (z : Wide) (h : Core47 z) :
    ∃ s ∈ z.G, ∀ x ∈ s, deg z.G x ≠ 1 := by
  by_contra! all
  have single (q : Edge) (hq : q ∈ z.G) : ∃ x, star z.G x = {q} := by
    obtain ⟨x,hx,one⟩ := all q hq
    obtain ⟨p,eq⟩ := card_eq_one.mp one
    have qp : q ∈ star z.G x := mem_filter.mpr ⟨hq,hx⟩
    rw [eq,mem_singleton] at qp
    exact ⟨x,by rw [eq,qp]⟩
  obtain ⟨a,b,c,d,e,_,v⟩ := z.five47 h single
  have ra := v.ra
  have rb := v.rb
  have rc := v.rc
  have rd := v.rd
  have re := v.re
  rcases z.simple47 h v with r|r|r
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact triangle47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact path47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact fork47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re

end Stars15.Wide
