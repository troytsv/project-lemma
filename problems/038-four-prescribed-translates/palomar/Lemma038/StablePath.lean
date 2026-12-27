module

public import Lemma038.StableEdge

@[expose] public section

/-! A two-arrow path at the recipient of fork charges. -/
namespace AbelianFour.Stability
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c : G}

private lemma path_mid {u v w p q : G} (ap : Free S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (pq : p ≠ q)
    (diff : u-v = p-q) (mid : u+w = v+v) : False := by
  have ne : u ≠ v := by
    intro eq
    exact pq (sub_eq_zero.mp (diff.symm.trans (sub_eq_zero.mpr eq)))
  exact Rows.forbidden ap hu hv ne hw mid

-- The same endpoint comes either from the first fork or from the forced turn.
private lemma path_second (ap : Free S) (ft : Free T) (h : Four T s a b c)
    (left : y+(a-b)+(a-s) ∈ S) (z : Second S y (b-s) (c-s) (a-s)) : False := by
  have ne : a+c ≠ b+b := fun e => h.bc (ft _ h.hb _ h.hc _ h.hd e).1
  exact path_mid ap left z.right z.top ne (by abel) (by abel)

theorem path_exclusion (ap : Free S) (ft : Free T) (sep : Separate T)
    (hy : y ∈ S) (h : Four T s a b c) (ab : Edge S T y s a b c)
    (bc : Edge S T y s b c a) :
    Third S y (a-s) (b-s) (c-s) ∧ Second S y (b-s) (c-s) (a-s) ∧ ¬ C S T y a := by
  have first : Third S y (a-s) (b-s) (c-s) := by
    rcases ab.cases with ⟨u,_⟩ | u
    · exfalso
      rcases bc.cases with ⟨v,_⟩ | v
      · refine path_second ap ft h ?_ v
        rw [show y+(a-b)+(a-s) = y+(a-s)+(a-s)-(b-s) by abel]
        exact u.left
      · have ne : a-b ≠ s-c := fun e =>
          h.ab.symm (sep a h.hb b h.hc s h.ha c h.hd h.bc e).1
        exact path_mid ap u.right hy v.tail ne (by abel) (by abel)
    · exact u
  have second : Second S y (b-s) (c-s) (a-s) := by
    rcases bc.cases with ⟨v,_⟩ | v
    · exact v
    · exfalso
      have ne : a+a ≠ b+b := fun e => h.bc (ft _ h.hb _ h.hc _ h.hb e).1
      exact path_mid ap first.top first.right v.left ne (by abel) (by abel)
  refine ⟨first,second,?_⟩
  intro pay
  rcases turn (Fund.front h.swap).swap pay ab.sole.2.1 with t | t
  · exact path_second ap ft h t.one second
  · apply first.absent
    rw [show y+(a-s)-(b-s)-(b-s) = y+(a-b)+(s-b) by abel]
    exact t.three

end AbelianFour.Stability
