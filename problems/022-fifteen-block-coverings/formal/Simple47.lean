import Five47
import Double47

open Finset
namespace Stars15.Wide

/-- The first three scalar obstructions on the labelled physical rows
leave only three simple graphs of maximum degree two. -/
def Simple47 (a b c d e : Edge) : Prop :=
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 1 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 1 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 1)

theorem simple47 (z : Wide) (h : Core47 z) {a b c d e : Edge} (v : Five47 z a b c d e) :
    Simple47 a b c d e := by
  have lim := v.limited
  rcases v.cases with ⟨ab,ac,ad,ae,_⟩|⟨ab,ac,ad,ae,_⟩|r|⟨ab,ac,ad,ae,_⟩|r
  · simp [ab,ac,ad,ae] at lim
  · simp [ab,ac,ad,ae] at lim
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    have ra := v.ra
    have rb := v.rb
    have rc := v.rc
    have rd := v.rd
    have re := v.re
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de] at ra rb rc rd re
    obtain ⟨small,avoid⟩ := double47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
    exact (avoid (v.tight small)).elim
  · simp [ab,ac,ad,ae] at lim
  · exact r

end Stars15.Wide
