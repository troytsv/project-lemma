module

public import Lemma038.StableLocal

@[expose] public section

/-! If two slots hit the singleton and the third misses it, all direct
charges are excluded. Forbidding a third fork uses the two roofs. -/
namespace AbelianFour.Stability
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c : G}

theorem first_no_direct (h : Four T s a b c) (m : First S y (a-s) (b-s) (c-s)) :
    ¬ C S T y a ∧ ¬ C S T y b ∧ ¬ C S T y c := by
  refine ⟨fun pay => shared (Fund.front h) pay m.left m.right,
    fun pay => shared (Fund.front h.swap) pay m.right m.left,?_⟩
  intro pay
  obtain ⟨q,hq,out⟩ := total_out pay
  rcases h.cases q hq with e|e|e|e <;> subst q
  · exact m.absent out.2.1
  · exact no_pair h.rot.swap pay out.2.1 m.right
  · exact no_pair (Fund.front h.rot).swap pay out.2.1 m.left
  · exact out.1 rfl

private lemma roof_block (ap : Free S) (ft : Free T) (hy : y ∈ S) (h : Four T s a b c)
    (M : y+(a-s)+(a-s)-(c-s) ∈ S) (rev : y+(c-s)-(a-s)-(a-s) ∈ S) : False :=
  Rows.forbidden ap rev hy (far ft (Fund.last h.swap).swap y) M (by abel)

private lemma opposite_first (h : Four T s a b c) (m : First S y (a-s) (b-s) (c-s))
    (v : V S T y s b) : First S y (b-s) (a-s) (c-s) := by
  rcases v.either h.swap with e|e
  · rcases e with A|B
    · exact A
    · exact (h.ab (B.sole.2.2 s h.ha h.ac.symm m.right)).elim
  · rcases e with A|B
    · exact (m.absent A.right).elim
    · exact (h.ad (B.sole.2.2 s h.ha h.ac.symm m.right)).elim

theorem first_no_three (ap : Free S) (ft : Free T) (hy : y ∈ S)
    (h : Four T s a b c) (m : First S y (a-s) (b-s) (c-s))
    (v : V S T y s b) : ¬ V S T y s c := by
  have other := opposite_first h m v
  intro w
  rcases w.either (Fund.last h).swap with e|e
  · rcases e with A|E
    · exact m.absent A.left
    rcases E.cases with ⟨B,_⟩|D
    · exact roof_block ap ft hy h m.roof B.below
    · exact roof_block ap ft hy h.swap other.roof D.right
  · rcases e with A|E
    · exact m.absent A.left
    rcases E.cases with ⟨B,_⟩|D
    · exact roof_block ap ft hy h.swap other.roof B.below
    · exact roof_block ap ft hy h m.roof D.right

end AbelianFour.Stability
