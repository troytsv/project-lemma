import Scalar47

open Finset
namespace Stars15.Wide

/-- Charge each incidence of a four with a site lying on three quints. -/
theorem triple_pay47 (z : Wide) (h : Core47 z) :
    (∑ x ∈ univ.filter (fun x => deg z.G x = 3), deg z.F x) ≤
      ∑ q ∈ z.G, z.tipCount q := by
  rw [← Inverse.incidences_one]
  unfold tipCount
  rw [sum_comm (s := z.G) (t := z.F)]
  apply sum_le_sum
  intro p hp
  have eq : (univ.filter (fun x => deg z.G x = 3)) ∩ p =
      p.filter (fun x => deg z.G x = 3) := by ext; simp [and_comm]
  rw [eq]
  refine (z.triple_row47 h p hp).trans ?_
  apply sum_le_sum
  intro q hq
  have ne : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp z.disj_parts hp hq
  simp [extra,ne,ne.symm,inter_comm]

/-- Fewer than three extra contacts leave a triple clear of every four. -/
theorem clear_triple47 (z : Wide) (h : Core47 z) (low : (∑ q ∈ z.G, z.tipCount q) < 3) :
    ∃ x : Site, deg z.G x = 3 ∧ star z.F x = ∅ ∧ load z.G z.w x = 93/4 := by
  let T := univ.filter (fun x => deg z.G x = 3)
  have pick : ∃ x ∈ T, star z.F x = ∅ := by
    by_contra! none
    have one (x : Site) (hx : x ∈ T) : 1 ≤ deg z.F x := card_pos.mpr (none x hx)
    have total := (sum_le_sum one).trans (z.triple_pay47 h)
    rw [sum_const,smul_eq_mul,mul_one] at total
    have many : 3 ≤ T.card := z.many_triples47 h
    omega
  obtain ⟨x,hx,free⟩ := pick
  refine ⟨x,(mem_filter.mp hx).2,free,?_⟩
  have loads := z.parts x
  have zero : load z.F z.w x = 0 := by rw [load,free,sum_empty]
  rwa [zero,zero_add,h.tight x,h.cap] at loads

private theorem five_sum47 {R : Type} [AddCommMonoid R] (g : Edge → R)
    {A : Family} (size : A.card = 5) {a b c d e : Edge} (enum : A = {a,b,c,d,e}) :
    (∑ q ∈ A, g q) = g a + (g b + (g c + (g d + g e))) := by
  rw [enum] at size ⊢
  have nd : [a,b,c,d,e].Nodup := by
    change (([a,b,c,d,e] : List Edge) : Multiset Edge).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length
    simpa using size
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  rw [sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne]

private theorem three_of_five47 (a b c d e : ℝ) (i j k l m : Bool)
    (count : (if i then 1 else 0) + ((if j then 1 else 0) + ((if k then 1 else 0) +
      ((if l then 1 else 0) + (if m then 1 else 0)))) = 3)
    (paid : (if i then a else 0) + ((if j then b else 0) + ((if k then c else 0) +
      ((if l then d else 0) + (if m then e else 0)))) = 93/4) :
    Hits47 a b c d e := by
  unfold Hits47
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> norm_num at count
  all_goals simp only [Bool.false_eq_true,↓reduceIte,add_zero,zero_add,← add_assoc] at paid
  all_goals simp [paid]

theorem hit47 (z : Wide) (h : Core47 z) {a b c d e : Edge}
    (enum : z.G = {a,b,c,d,e}) (low : (∑ q ∈ z.G, z.tipCount q) < 3) :
    Hits47 (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,degree,_,loadx⟩ := z.clear_triple47 h low
  have cnt := five_sum47 (fun q => if x ∈ q then (1:ℕ) else 0) h.five enum
  have wt := five_sum47 (fun q => if x ∈ q then z.w q else 0) h.five enum
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at cnt
  rw [← sum_filter] at wt
  apply three_of_five47 _ _ _ _ _ (decide (x ∈ a)) (decide (x ∈ b)) (decide (x ∈ c))
    (decide (x ∈ d)) (decide (x ∈ e))
  · simpa only [decide_eq_true_eq] using cnt.symm.trans degree
  · simpa only [decide_eq_true_eq] using wt.symm.trans loadx

end Stars15.Wide
