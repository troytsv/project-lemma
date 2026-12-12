import Transfer47
import Slack47

open Finset
namespace Stars15.Wide

/- Repeated intersections. All row estimates keep the full ambient family,
   so other repetitions, including triple intersections, cost at least zero. -/
private structure Contact47 (z : Wide) (a b : Edge) : Prop where
  left : a ∈ z.F
  right : b ∈ z.F
  ne : a ≠ b
  twice : 2 ≤ (a ∩ b).card

variable {z : Wide} {a b c d : Edge}

private theorem Contact47.rev (ab : Contact47 z a b) : Contact47 z b a :=
  ⟨ab.right,ab.left,ab.ne.symm,by rw [inter_comm]; exact ab.twice⟩

private noncomputable def row47 (z : Wide) (a : Edge) : ℝ :=
  ∑ b ∈ z.F, (extra a b : ℝ) * z.w b

private theorem take47 (z : Wide) {A : Family} (inc : A ⊆ z.F) :
    (∑ p ∈ A, row47 z p) ≤ z.repeatCost z.F ∧
    (∑ p ∈ A, (5-z.w p)) ≤ z.D z.F := by
  constructor
  · exact sum_le_sum_of_subset_of_nonneg inc fun _ _ _ =>
      sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq))
  · exact sum_le_sum_of_subset_of_nonneg inc fun p hp _ => z.deficit p hp

private theorem Contact47.cost (ab : Contact47 z a b) :
    z.w b ≤ (extra a b : ℝ) * z.w b := by
  apply le_mul_of_one_le_left (z.hw b (z.in_s ab.right))
  have h : 1 ≤ extra a b := by
    rw [extra,ite_eq_right ab.ne]
    have := ab.twice
    omega
  exact_mod_cast h

private theorem Contact47.one (ab : Contact47 z a b) : z.w b ≤ row47 z a :=
  ab.cost.trans (single_le_sum (f := fun q => (extra a q : ℝ) * z.w q)
    (fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq))) ab.right)

private theorem Contact47.two (ab : Contact47 z a b) (ac : Contact47 z a c)
    (bc : b ≠ c) : z.w b + z.w c ≤ row47 z a := by
  have sub : ({b,c} : Family) ⊆ z.F := by simp [insert_subset_iff,ab.right,ac.right]
  have h : (∑ q ∈ ({b,c} : Family), (extra a q : ℝ) * z.w q) ≤ row47 z a :=
    sum_le_sum_of_subset_of_nonneg sub
      (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq)))
  rw [sum_pair bc] at h
  exact (add_le_add ab.cost ac.cost).trans h

private theorem matching47 (ab : Contact47 z a b) (cd : Contact47 z c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    20 - z.D z.F ≤ z.repeatCost z.F := by
  have sub : ({a,b,c,d} : Family) ⊆ z.F := by
    simp [insert_subset_iff,ab.left,ab.right,cd.left,cd.right]
  obtain ⟨r,h⟩ := take47 z sub
  have ha : a ∉ ({b,c,d} : Family) := by simp [ab.ne,ac,ad]
  have hb : b ∉ ({c,d} : Family) := by simp [bc,bd]
  rw [sum_insert ha,sum_insert hb,sum_pair cd.ne] at r h
  linarith only [r,h,ab.one,ab.rev.one,cd.one,cd.rev.one]

private theorem triangle47 (ab : Contact47 z a b) (bc : Contact47 z b c)
    (ca : Contact47 z c a) (small : z.D z.F ≤ 10) :
    20 - z.D z.F ≤ z.repeatCost z.F := by
  have sub : ({a,b,c} : Family) ⊆ z.F := by simp [insert_subset_iff,ab.left,ab.right,bc.right]
  obtain ⟨r,h⟩ := take47 z sub
  have ha : a ∉ ({b,c} : Family) := by simp [ab.ne,ca.ne.symm]
  rw [sum_insert ha,sum_pair bc.ne] at r h
  linarith only [r,h,small,ab.two ca.rev bc.ne,bc.two ab.rev ca.ne,ca.two bc.rev ab.ne]

/-- Every deletion still leaves a contact. -/
private theorem avoid47 (z : Wide) (ten : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s)
    (a : Edge) (ha : a ∈ z.F) :
    ∃ b c, Contact47 z b c ∧ b ≠ a ∧ c ≠ a := by
  by_contra none
  apply bad
  refine ⟨z.F.erase a, (erase_subset _ _).trans (filter_subset _ _),
    by rw [card_erase_of_mem ha,ten], fun p hp => z.size_F (mem_erase.mp hp).2, ?_⟩
  intro p hp q hq ne
  obtain ⟨pa,pf⟩ := mem_erase.mp hp
  obtain ⟨qa,qf⟩ := mem_erase.mp hq
  have pos := card_pos.mpr (z.hi p (z.in_s pf) q (z.in_s qf))
  by_contra notone
  exact none ⟨p,q,⟨pf,qf,ne,by omega⟩,pa,qa⟩

theorem ten_repeat47 (z : Wide) (cap : z.C = 93/4) (ten : z.F.card = 10)
    (bad : ¬ Stars15.Envelope.Nine z.s) :
    5 ≤ z.D z.F ∧ z.highCost z.F ≤ 4*z.D z.F - 20 := by
  have small : z.D z.F ≤ 10 := by
    have h := z.accounting
    rw [ten] at h
    norm_num at h
    linarith only [h,z.balance,cap,z.S_nonneg,z.P_nonneg,z.delta_nonneg]
  have bound : 20 - z.D z.F ≤ z.repeatCost z.F := by
    by_contra fail
    -- In the absence of disjoint contacts, extend any oriented contact
    -- by another one avoiding its first endpoint. Three steps close a triangle.
    have extend {a b : Edge} (ab : Contact47 z a b) :
        ∃ c, Contact47 z b c ∧ c ≠ a := by
      obtain ⟨c,d,cd,ca,da⟩ := avoid47 z ten bad a ab.left
      by_cases bc : b = c
      · subst c; exact ⟨d,cd,da⟩
      by_cases bd : b = d
      · subst d; exact ⟨c,cd.rev,ca⟩
      exact (fail (matching47 ab cd ca.symm da.symm bc bd)).elim
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < z.F.card by omega)
    obtain ⟨a,b,ab,_,_⟩ := avoid47 z ten bad x hx
    obtain ⟨c,bc,ca⟩ := extend ab
    obtain ⟨d,cd,db⟩ := extend bc
    by_cases ad : a = d
    · subst d; exact fail (triangle47 ab bc cd small)
    exact fail (matching47 ab cd ca.symm ad bc.ne db.symm)
  constructor <;> linarith only [bound,z.pay z.F Subset.rfl,z.high_nonneg z.F]

end Stars15.Wide
