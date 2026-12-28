module

public import Lemma040.EightPick
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The residual vector prices occurrences of points, retaining repeated masks. -/
namespace Eight
open Column Finset
set_option autoImplicit false

theorem vec_at (g : Nat → Nat) {j : Nat} (hj : j < 16) :
    (vec g)[j]?.getD 0 = g j := by
  simp [vec,List.getElem?_range hj]

theorem vec_len (g : Nat → Nat) : (vec g).length = 16 := by simp [vec]

theorem dot_expand (q r : List Nat) :
    dot q r = ∑ j ∈ range 16, q[j]?.getD 0 * r[j]?.getD 0 := by
  let g := fun j : Nat => q[j]?.getD 0 * r[j]?.getD 0
  change (vec g).sum = _
  rw [all_sum _ (vec_len _)]
  exact sum_congr rfl (fun j hj => vec_at g (mem_range.mp hj))

theorem volume (q : List Nat) (hq : q.length = 16) (x : Nat) :
    cost q x = ∑ j ∈ range 16, if x.testBit j then q[j]?.getD 0 else 0 := by
  rw [cost_sum q hq,cells,Finset.sum_filter]

private theorem constSum (U : Finset Point) (a : Nat) : (∑ _ ∈ U, a) = a * U.card := by
  rw [Nat.mul_comm]
  exact Finset.sum_const_nat (fun _ _ => rfl)

private theorem scaleSum (U : Finset Point) (c : Nat) (f : Point → Nat) :
    (∑ x ∈ U, c * f x) = c * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih => rw [sum_insert hi, sum_insert hi, ih, Nat.mul_add]

theorem cost_on {s : Pos} {a : Family} {U : Finset Point} (hu : Pool s a U)
    {q : List Nat} (hq : q.length = 16) :
    ∑ i ∈ U, cost q (a.row i) = dot q (rems s) := by
  simp_rw [volume q hq]
  rw [sum_comm,dot_expand]
  apply sum_congr rfl
  intro j hj
  rw [hu.get (mem_range.mp hj),← Finset.sum_filter,constSum]

theorem size_on {s : Pos} {a : Family} {U : Finset Point} (hu : Pool s a U) :
    ∑ i ∈ U, count (a.row i) = (rems s).sum := by
  unfold count
  rw [cost_on hu (show (List.replicate 16 1).length = 16 by decide),
    dot_expand,all_sum _ (show (rems s).length = 16 from vec_len _)]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [List.getElem?_replicate,ite_eq_left lt]
  simp

theorem contact_sum {s : Pos} {a : Family} {U : Finset Point} (hu : Pool s a U)
    (y : Nat) : ∑ i ∈ U, cost (bitrow y) (a.row i) = cost (rems s) y := by
  rw [cost_on hu (show (bitrow y).length = 16 from vec_len _),dot_expand,
    volume _ (show (rems s).length = 16 from vec_len _) y]
  apply sum_congr rfl
  intro j hj
  rw [bitrow,vec_at _ (mem_range.mp hj)]
  cases hy : y.testBit j <;> simp

theorem self_cost (x : Nat) : cost (bitrow x) x = count x := by
  rw [cost_sum _ (show (bitrow x).length = 16 from vec_len _),count_card,
      Finset.card_eq_sum_ones]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h,b⟩ := mem_cells.mp hj
  rw [bitrow,vec_at _ h,ite_eq_left b]

theorem meet_cost_pos {x y : Nat} (hx : intersects x y) :
    1 ≤ cost (bitrow y) x := by
  obtain ⟨j,hj,hx,hy⟩ := hx
  rw [cost_sum _ (show (bitrow y).length = 16 from vec_len _)]
  have v := single_le_sum (f := fun k : Nat => (bitrow y)[k]?.getD 0)
    (fun _ _ => Nat.zero_le _) (mem_cells.mpr ⟨hj,hx⟩)
  rw [bitrow,vec_at _ hj,ite_eq_left hy] at v
  exact v

theorem reserve {U : Finset Point} {i : Point} (hi : i ∈ U)
    (f : Point → Nat) (m : Nat) (h : ∀ j ∈ U, m ≤ f j) :
    f i + m*(U.card-1) ≤ ∑ j ∈ U, f j := by
  have e : (∑ _ ∈ U.erase i, m) ≤ ∑ j ∈ U.erase i, f j :=
    sum_le_sum (fun j hj => h j (mem_of_mem_erase hj))
  rw [constSum,card_erase_of_mem hi] at e
  rw [← Finset.add_sum_erase U f hi]
  exact Nat.add_le_add_left e _

theorem point_fit {s : Pos} {a : Family} {U : Finset Point}
    (old : Occurs s a) (hu : Pool s a U) {i : Point} (hi : i ∈ U) :
    Fit s (a.row i) ∧ left s + 3 ≤ cost (rems s) (a.row i) := by
  have b (j : Point) :
      cost (bitrow (a.row j)) (a.row i) + left s ≤ cost (rems s) (a.row j) + 1 := by
    have z := reserve hi (fun k => cost (bitrow (a.row j)) (a.row k)) 1
      (fun k _ => meet_cost_pos (a.hit k j))
    rw [hu.card,one_mul,contact_sum hu] at z
    omega
  constructor
  · intro y hy
    obtain ⟨j,rfl⟩ := old.present y hy
    exact ⟨a.hit i j,b j⟩
  · have z := b i
    rw [self_cost] at z
    have := a.large i
    omega

theorem underprice {s : Pos} {a : Family} {U : Finset Point}
    (hu : Pool s a U) {f : Fee} (len : f.q.length = 16)
    (hp : dot f.q (rems s) < f.c * (rems s).sum + f.u * left s) :
    ∃ i ∈ U, cheap f (a.row i) := by
  apply Classical.byContradiction
  intro no
  have z : (∑ i ∈ U, (f.c * count (a.row i) + f.u)) ≤ ∑ i ∈ U, cost f.q (a.row i) := by
    apply sum_le_sum
    intro i hi
    exact Nat.le_of_not_lt (fun h => no ⟨i,hi,h⟩)
  rw [sum_add_distrib,scaleSum,size_on hu,constSum,hu.card,cost_on hu len] at z
  exact Nat.not_le_of_lt hp z
end Eight
