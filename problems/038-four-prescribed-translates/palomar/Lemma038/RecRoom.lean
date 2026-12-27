module

public import Lemma038.RecMark
public import Lemma038.RecFirst

@[expose] public section

/-! A row whose marked point is recoverable has no direct cycle.
A second restriction will leave at most one ordinary fork. -/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c j : G}

/-- An ordinary payment from a slot pointing to s can come only from the
actual full row behind this arrow. The weaker table conditions alone
would not retain this premise. -/
lemma first_full (hs : s ∈ T) (v : V S T y s a) (hit : y+(a-s) ∈ S) :
    Full S T (y+(a-s)) := by
  obtain ⟨x,_,full,_,q,p,h,m⟩ := v
  rcases m with ⟨e,_⟩|⟨out,_⟩
  · rwa [← e]
  exact (h.ac (out.2.2 s hs h.ab.symm hit)).elim

lemma first_forced (h : Four T s a b c) (v : V S T y s a)
    (hit : y+(a-s) ∈ S) (absent : y+(c-s) ∉ S) :
    First S y (a-s) (b-s) (c-s) := by
  rcases v.either h with (f|e)|(f|e)
  · exact f
  · exact (h.ac (e.sole.2.2 s h.ha h.ab.symm hit)).elim
  · exact (absent f.right).elim
  · exact (h.ad (e.sole.2.2 s h.ha h.ab.symm hit)).elim

lemma two_targets (h : Four T s a b c) (ab : y+(a-b) ∈ S) (ac : y+(a-c) ∈ S)
    (miss : y+(a-s) ∉ S) : ¬ V S T y s a := by
  intro v
  rcases v.either h with (f|e)|(f|e)
  · exact miss f.left
  · exact h.cd.symm (e.sole.2.2 c h.hd h.bd ac)
  · exact miss f.left
  · exact h.cd (e.sole.2.2 b h.hc h.bc ab)

variable [DecidableEq G]

lemma at_most_one (ap : Free S) (ft : Free T) (hy : y ∈ S) (h : Four T s a b c)
    (fromA : V S T y s a → First S y (a-s) (b-s) (c-s))
    (ban : First S y (a-s) (b-s) (c-s) → ¬ V S T y s b)
    (last : ¬ V S T y s b ∨ ¬ V S T y s c) :
    (Vslot S T y s).card ≤ 1 := by
  have one : ∃ p, ∀ q ∈ Vslot S T y s, q = p := by
    by_cases va : V S T y s a
    · have f := fromA va
      refine ⟨a,?_⟩
      intro q hq
      obtain ⟨mem,v⟩ := mem_filter.mp hq
      obtain ⟨ne,live⟩ := mem_erase.mp mem
      rcases h.cases q live with e|e|e|e <;> subst q
      · exact (ne rfl).elim
      · rfl
      · exact (ban f v).elim
      · exact (first_alone ap ft hy h f v).elim
    rcases last with nb|nc
    · refine ⟨c,?_⟩
      intro q hq
      obtain ⟨mem,v⟩ := mem_filter.mp hq
      obtain ⟨ne,live⟩ := mem_erase.mp mem
      rcases h.cases q live with e|e|e|e <;> subst q
      · exact (ne rfl).elim
      · exact (va v).elim
      · exact (nb v).elim
      · rfl
    · refine ⟨b,?_⟩
      intro q hq
      obtain ⟨mem,v⟩ := mem_filter.mp hq
      obtain ⟨ne,live⟩ := mem_erase.mp mem
      rcases h.cases q live with e|e|e|e <;> subst q
      · exact (ne rfl).elim
      · exact (va v).elim
      · rfl
      · exact (nc v).elim
  obtain ⟨p,hp⟩ := one
  exact card_le_one.mpr fun q hq r hr => (hp q hq).trans (hp r hr).symm

/-- R records the original triple sum through the column j in row y. -/
def Transfer (S T : Finset G) (y s z : G) : Prop :=
  Single S T y s ∧ (Vslot S T y s).card ≤ 1 ∧
    ∃ j, Mark S T y j ∧ z = y+j

lemma inverse : ∀ y s z w, Transfer S T y s z → Transfer S T y s w → z = w := by
  rintro y s z w ⟨_,_,j,m,rfl⟩ ⟨_,_,p,t,rfl⟩
  rw [m.same t]

lemma room : ∀ y s z, Transfer S T y s z → (bill S T y s).card ≤ 3 := by
  rintro y s z ⟨sing,v,j,mark,_⟩
  have zero : (Cslot S T y s).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro p hp
    exact mark.no_cycle p (mem_filter.mp hp).2
  exact (bill_bound sing).trans (by omega)

end AbelianFour.Stability.Recognition
