module

public import Lemma038.StableEdge

@[expose] public section

/-! Recovering the triple column at its chosen row and excluding direct cycles. -/
namespace AbelianFour.Stability.Recognition

variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y j p : G}

def Mark (S T : Finset G) (y j : G) : Prop :=
  (∀ p ∈ T, p ≠ j → y+(p-j) ∉ S) ∧
    ∃ d k i, Four T j d k i ∧ y+(j-d) ∈ S ∧ y+(j-k) ∈ S ∧ y+(i-d) ∉ S

lemma Mark.same (a : Mark S T y j) (b : Mark S T y p) : j = p := by
  obtain ⟨nj,d,k,i,h,jd,jk,id₀⟩ := a
  obtain ⟨np,e,f,g,t,pe,pf,_⟩ := b
  rcases h.cases p t.ha with eq | eq | eq | eq
  · exact eq.symm
  · subst p
    exact (np j h.ha h.ab jd).elim
  · subst p
    exact (np j h.ha h.ac jk).elim
  · subst p
    -- The remaining candidate i can point only to k.
    have force : ∀ z ∈ T, i ≠ z → y+(i-z) ∈ S → z = k := by
      intro z hz iz hit
      rcases h.cases z hz with r | r | r | r
      · subst z
        exact (nj i h.hd h.ad.symm hit).elim
      · subst z
        exact (id₀ hit).elim
      · exact r
      · exact (iz r.symm).elim
    exact (t.bc ((force e t.hb t.ab pe).trans (force f t.hc t.ac pf).symm)).elim

lemma Mark.no_cycle (a : Mark S T y j) (p : G) : ¬ C S T y p := by
  obtain ⟨nj,d,k,i,h,jd,jk,_⟩ := a
  rintro ⟨_,_,q,u,v,t,_,out,inc,uv,vu,_⟩
  have jq : j ≠ q := by
    intro eq
    subst j
    exact nj p t.hb t.ab.symm out.2.1
  have jp : j ≠ p := by
    intro eq
    subst j
    exact h.bc ((out.2.2 d h.hb h.ab jd).trans (out.2.2 k h.hc h.ac jk).symm)
  have other : j = u ∨ j = v := by
    rcases t.cases j h.ha with r | r | r | r
    · exact (jq r).elim
    · exact (jp r).elim
    · exact .inl r
    · exact .inr r
  -- The complementary pair has no internal arrow, and q receives from p alone.
  have force : ∀ z ∈ T, j ≠ z → y+(j-z) ∈ S → z = p := by
    intro z hz jz hit
    rcases t.cases z hz with r | r | r | r
    · subst z
      exact (jp (inc j h.ha jq hit)).elim
    · exact r
    · subst z
      rcases other with e | e
      · exact (jz e).elim
      · subst j
        exact (vu hit).elim
    · subst z
      rcases other with e | e
      · subst j
        exact (uv hit).elim
      · exact (jz e).elim
  exact h.bc ((force d h.hb h.ab jd).trans (force k h.hc h.ac jk).symm)

end AbelianFour.Stability.Recognition
