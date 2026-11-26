import GradedTree

namespace CoverForty.GradedPrice
open Finset Incidence PriceCertificate BranchPrice

def State.fixedCost (s : State) (usage : Finset Block → ℕ) : ℕ :=
  (s.fixed.map fun m => usage (maskRow m)).sum

def State.axis (s : State) (j : Fin s.axes.length) : Finset Block := maskRow (s.axes.get j)

def State.Fits (s : State) (R : Finset Block) : Prop :=
  (∀ i, s.fixedCost (fun T => coordUse T i) + coordUse R i ≤ 12) ∧
  (∀ j, s.fixedCost (fun T => extraUse T (s.axis j)) + extraUse R (s.axis j) ≤ 8)

instance (s : State) (R : Finset Block) : Decidable (s.Fits R) := by
  unfold State.Fits
  infer_instance

def State.lowCandidates (s : State) : Finset (Finset Block) :=
  (s.lows.toFinset.image maskRow).filter (fun R => s.Fits R ∧
    s.fixedCost (fun T => extraUse T R) ≤ 5)

theorem State.Fits.mono {s : State} {R T : Finset Block} (fits : s.Fits T) (sub : R ⊆ T) :
    s.Fits R := by
  constructor
  · intro i
    refine (Nat.add_le_add_left ?_ _).trans (fits.1 i)
    unfold coordUse
    by_cases mem : i ∈ R
    · simp [mem,sub mem]
    · simp [mem]
  · intro j
    refine (Nat.add_le_add_left ?_ _).trans (fits.2 j)
    unfold extraUse
    exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter sub Subset.rfl)) _

private theorem fixed_sum {B : Blocks} {s : State} (r : s.Realized B)
    (f : Finset Block → ℕ) :
    (∑ x ∈ r.placed.toFinset, f (row B x)) = s.fixedCost f := by
  rw [List.sum_toFinset _ r.distinct]
  change (r.placed.map (fun x => f (row B x))).sum = (s.fixed.map (fun m => f (maskRow m))).sum
  simp only [← Function.comp_apply (f := f)]
  rw [← List.map_map,r.placement,List.map_map]

private theorem axis_realized {B : Blocks} {s : State} (r : s.Realized B)
    (j : Fin s.axes.length) : ∃ x ∈ r.placed, row B x = s.axis j := by
  have m := r.axesPlaced (s.axes.get j) (List.get_mem _ _)
  have p : s.axis j ∈ s.fixed.map maskRow := List.mem_map.mpr ⟨_,m,rfl⟩
  rw [← r.placement] at p
  exact List.mem_map.mp p

private theorem sum_anchor_excess {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (x : Point) (size : rank B x = 4) :
    (∑ y : Point, extraUse (row B y) (row B x)) ≤ 8 := by
  have swap (y : Point) : extraUse (row B y) (row B x) = excess B x y := by
    simp [extraUse,excess,hits,inter_comm]
  simp_rw [swap]
  have diag : excess B x x = 3 := by
    have r : (row B x).card = 4 := size
    simp [excess,hits,r]
  rw [← sum_erase_add (s := univ) (f := excess B x) (mem_univ x),diag]
  have h := row_budget cap cov x
  rw [size] at h
  omega

theorem physical_fit {B : Blocks} {s : State} (r : s.Realized B)
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B) {x : Point}
    (hx : x ∉ r.placed) : s.Fits (row B x) := by
  have consume (f : Finset Block → ℕ) :
      s.fixedCost f + f (row B x) ≤ ∑ y : Point, f (row B y) := by
    have outside : x ∉ r.placed.toFinset := by simpa using hx
    have h := sum_le_sum_of_subset (f := fun y => f (row B y))
      (subset_univ (insert x r.placed.toFinset))
    rw [sum_insert outside,fixed_sum r,add_comm] at h
    exact h
  constructor
  · intro i
    refine (consume (fun T => coordUse T i)).trans ?_
    simpa [coordUse,row,sum_ite_mem] using cap i
  · intro j
    obtain ⟨a,ha,eq⟩ := axis_realized r j
    rw [← eq]
    exact (consume (fun T => extraUse T (row B a))).trans (sum_anchor_excess cap cov a (r.placedLow a ha))

theorem physical_low {B : Blocks} {s : State} (r : s.Realized B)
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B) {x : Point}
    (hx : x ∉ r.placed) (lo : rank B x = 4) : row B x ∈ s.lowCandidates := by
  obtain ⟨m,hm,eq⟩ := r.lowComplete x hx lo
  refine mem_filter.mpr ⟨mem_image.mpr ⟨m,List.mem_toFinset.mpr hm,eq.symm⟩,
    physical_fit r cap cov hx,?_⟩
  have sub : r.placed.toFinset ⊆ univ.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro e
    exact hx (List.mem_toFinset.mp (e ▸ hy))
  have h := sum_le_sum_of_subset (f := excess B x) sub
  have budget := row_budget cap cov x
  rw [lo] at budget
  rw [← fixed_sum r]
  have same (y : Point) : extraUse (row B y) (row B x) = excess B x y := by
    simp [extraUse,excess,hits,inter_comm]
  simp_rw [same]
  omega

structure Dual where
  unit : ℕ
  coords : List ℕ
  excesses : List ℕ
  rankPrice : ℕ

def Dual.cp (p : Dual) (i : Block) : ℕ := p.coords.getD i.val 0
def Dual.ep (p : Dual) {s : State} (j : Fin s.axes.length) : ℕ := p.excesses.getD j.val 0

def Dual.bill (p : Dual) (s : State) (R : Finset Block) : ℕ :=
  gradedCost s.axis p.cp p.ep p.rankPrice R

def Dual.remaining (p : Dual) (s : State) : ℕ :=
  ((∑ i, p.cp i * 12) + (∑ j : Fin s.axes.length, p.ep j * 8) + p.rankPrice*20)
    - s.fixedCost (p.bill s)

/-- Only expand a transversal when it could still violate the unit price.
The recursion stops when the row reaches the high-rank threshold. -/
def highCheck (s : State) (p : Dual) : ℕ → Finset Block → Bool
  | 0, R => decide (¬ s.Fits R ∨ p.unit ≤ p.bill s R)
  | n+1, R => if ¬s.Fits R ∨ p.unit ≤ p.bill s R then true
    else if 5 ≤ R.card then false
    else (List.finRange 15).all (fun i =>
      if i ∈ R then true else highCheck s p n (insert i R))

private theorem highCheck_sound {s : State} {p : Dual} {n : ℕ} {R T : Finset Block}
    (ht : s.Fits T) (big : 5 ≤ T.card) (sub : R ⊆ T)
    (valid : highCheck s p n R = true) : p.unit ≤ p.bill s T := by
  induction n generalizing R with
  | zero =>
    have check : ¬ s.Fits R ∨ p.unit ≤ p.bill s R := of_decide_eq_true valid
    rcases check with bad | pay
    · exact False.elim (bad (ht.mono sub))
    · exact pay.trans (gradedCost_mono s.axis p.cp p.ep p.rankPrice sub)
  | succ n ih =>
    unfold highCheck at valid
    split at valid
    · rename_i check
      rcases check with bad | pay
      · exact False.elim (bad (ht.mono sub))
      · exact pay.trans (gradedCost_mono s.axis p.cp p.ep p.rankPrice sub)
    · split at valid
      · contradiction
      · rename_i small
        obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card (show R.card < T.card by omega)
        have checks := List.all_eq_true.mp valid i (List.mem_finRange _)
        rw [ite_eq_right out] at checks
        exact ih (insert_subset hi sub) checks

inductive Leaf where
  | few
  | dual (p : Dual)

def checkLeaf (s : State) : Leaf → Prop
  | .few => s.lowCandidates.card + 20 < 40 - s.fixed.length
  | .dual p =>
      p.remaining s + (∑ R ∈ s.lowCandidates, (p.unit - p.bill s R)) <
        (40 - s.fixed.length) * p.unit ∧
      ∀ m ∈ s.transversals, highCheck s p 5 (maskRow m) = true

instance (s : State) (l : Leaf) : Decidable (checkLeaf s l) := by
  rcases l with _ | p <;> unfold checkLeaf <;> infer_instance

theorem physical_remaining {B : Blocks} {s : State} (r : s.Realized B)
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B) (p : Dual) :
    (∑ x ∈ univ \ r.placed.toFinset, p.bill s (row B x)) ≤ p.remaining s := by
  have axes (j : Fin s.axes.length) := axis_realized r j
  choose a ha eq using axes
  have bound := residual_graded_price_bound cap cov a (fun j => r.placedLow _ (ha j))
    p.cp p.ep p.rankPrice r.placed.toFinset
  dsimp only at bound
  simp_rw [eq] at bound
  change (∑ x ∈ univ \ r.placed.toFinset, p.bill s (row B x)) +
    (∑ x ∈ r.placed.toFinset, p.bill s (row B x)) ≤ _ at bound
  rw [fixed_sum r] at bound
  unfold Dual.remaining
  omega

theorem checkLeaf_sound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (s : State) (l : Leaf)
    (r : s.Realized B) (valid : checkLeaf s l) : False := by
  classical
  let S : Finset Point := univ \ r.placed.toFinset
  have count : S.card = 40 - s.fixed.length := by
    have sizes := congrArg List.length r.placement
    simp only [List.length_map] at sizes
    simp [S,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup r.distinct,sizes]
  have outside (x : Point) (hx : x ∈ S) : x ∉ r.placed := by
    simpa using (mem_sdiff.mp hx).2
  have unique : Set.InjOn (row B) {x | x ∈ S ∧ rank B x = 4} := by
    intro x hx y hy eq
    exact r.distinctLow ⟨outside x hx.1,hx.2⟩ ⟨outside y hy.1,hy.2⟩ eq
  have low (x : Point) (hx : x ∈ S) (lo : rank B x = 4) : row B x ∈ s.lowCandidates :=
    physical_low r cap cov (outside x hx) lo
  rcases l with _ | p
  · apply graded_few_contradiction cap cov S unique s.lowCandidates low
    rw [count]
    exact valid
  · obtain ⟨shortfall,hi⟩ := valid
    have high (x : Point) (hx : x ∈ S) (big : 4 < rank B x) : p.unit ≤ p.bill s (row B x) := by
      obtain ⟨m,hm,sub⟩ := r.highComplete x (outside x hx) big
      exact highCheck_sound (physical_fit r cap cov (outside x hx)) big sub (hi m hm)
    apply graded_leaf_contradiction S (fun x _ => min_rank cap cov x)
      unique s.lowCandidates (p.bill s) p.unit (p.remaining s) low high (physical_remaining r cap cov p)
    rw [count]
    exact shortfall

#print axioms checkLeaf_sound
end CoverForty.GradedPrice
