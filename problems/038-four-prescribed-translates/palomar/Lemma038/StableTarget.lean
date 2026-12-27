module

public import Lemma038.StableEdge

@[expose] public section

namespace AbelianFour.Stability
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c : G}

/- At the other row of the direct charge, fix the order s → b → a → c → s.
   Its first two displacements rule out Second at a and Third at c.
   The two remaining geometries would put the row y+(a-b) in the middle. -/
private lemma target_turn (ap : Free S) (ft : Free T) (sep : Separate T) (hy : y ∈ S)
    (h : Four T s b a c) (ab : Edge S T y s a b c) (cb : Edge S T y s c b a)
    (tr : Turn S y b s a c) : False := by
  rcases ab.cases with ⟨ba,_⟩|da
  · have back := (ap _ tr.one _ hy _ ba.below (by abel)).1
    have diag : b+b = s+a := by
      calc
        _ = y+(b-s)+(b-a)-y+(s+a) := by abel
        _ = s+a := by rw [back]; abel
    exact h.ab (ft _ h.ha _ h.hb _ h.hc diag.symm).1
  rcases cb.cases with ⟨bc,_⟩|dc
  · refine Rows.forbidden ap da.tail da.row ?_ bc.right (by abel)
    intro e
    exact Rows.step_ne _ h.ad.symm (sub_eq_iff_eq_add.mp e).symm
  · have back := (ap _ tr.two _ hy _ dc.tail (by abel)).1
    have eq : b-s = c-a := by
      calc
        _ = y+(b-s)+(a-c)-y+(c-a) := by abel
        _ = c-a := by rw [back]; abel
    exact h.bd (sep b h.hb s h.ha c h.hd a h.hc h.ab.symm eq).1

/-- Two charges pointing to b exclude a direct cycle charge at b. -/
theorem target_exclusion (ap : Free S) (ft : Free T) (sep : Separate T) (hy : y ∈ S)
    (h : Four T s a b c) (ab : Edge S T y s a b c) (cb : Edge S T y s c b a) :
    ¬ C S T y b := by
  intro pay
  obtain ⟨q,hq,out⟩ := total_out pay
  have hit : y+(b-s) ∈ S := by
    rcases h.cases q hq with e|e|e|e <;> subst q
    · exact out.2.1
    · exact (opposite ap hy h.bc ab.sole.2.1 out.2.1).elim
    · exact (out.1 rfl).elim
    · exact (opposite ap hy h.cd.symm cb.sole.2.1 out.2.1).elim
  rcases turn h.swap pay hit with tr|tr
  · exact target_turn ap ft sep hy h.swap ab cb tr
  · exact target_turn ap ft sep hy (Fund.last h.swap) cb ab tr

end AbelianFour.Stability
