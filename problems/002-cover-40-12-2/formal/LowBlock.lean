import TripleFork
import IncidenceBounds
import CoveringNumber

namespace CoverForty.Incidence
open Finset

private def indicator (B : Blocks) (i : Block) (x : Point) : ℕ :=
  if x ∈ B i then 1 else 0

private theorem intersection_sum (B : Blocks) (A : Finset Point) (i : Block) :
    ∑ x ∈ A, indicator B i x = (A ∩ B i).card := by
  classical
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1

private theorem hits_sum (B : Blocks) (x y : Point) :
    hits B x y = ∑ i, indicator B i x * indicator B i y := by
  classical
  have term (i : Block) : indicator B i x * indicator B i y =
      if i ∈ row B x ∩ row B y then 1 else 0 := by
    by_cases hx : x ∈ B i <;> by_cases hy : y ∈ B i <;> simp [indicator,row,hx,hy]
  simp only [term, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
    univ_inter, hits]
  rfl

theorem intersection_mass (B : Blocks) (A : Finset Point) :
    ∑ i, (A ∩ B i).card = ∑ x ∈ A, rank B x := by
  simp only [← intersection_sum, sum_comm (s := univ) (t := A)]
  apply sum_congr rfl
  intro x _
  simp only [indicator,rank,row,card_filter]

theorem intersection_moment (B : Blocks) (S A : Finset Point) :
    ∑ i, (S ∩ B i).card * (A ∩ B i).card = ∑ x ∈ S, ∑ y ∈ A, hits B x y := by
  simp_rw [hits_sum]
  simp_rw [sum_comm (s := A) (t := (univ : Finset Block)), ← mul_sum]
  rw [sum_comm (s := S) (t := univ)]
  simp only [← sum_mul, intersection_sum]

private theorem local_excess {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {A : Finset Point} {x : Point} (lowx : rank B x = 4) :
    ∑ y ∈ A.erase x, excess B x y ≤ 5 := by
  have sub : A.erase x ⊆ univ.erase x := erase_subset_erase _ (subset_univ _)
  have h := sum_le_sum_of_subset (f := excess B x) sub
  have b := row_budget cap cov x
  omega

private theorem hit_mass_row {B : Blocks} (cov : L14.CoversPairs B) {A : Finset Point}
    {x : Point} (hx : x ∈ A) (rx : rank B x = 4) (sz : A.card = 12) :
    ∑ y ∈ A, hits B x y = (∑ y ∈ A.erase x, excess B x y) + 15 := by
  have term (y : Point) : hits B x y = excess B x y + 1 :=
    (Nat.sub_add_cancel (positive_hits cov x y)).symm
  have diag : hits B x x = 4 := by simpa [hits,rank] using rx
  rw [← sum_erase_add (s := A) (f := hits B x) hx, diag]
  simp only [term, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    card_erase_of_mem hx, sz]
  omega

/-- Every member of a full block of low points spends all five repeat
incidences inside it. Each other block meets it in two or three points. -/
theorem full_low_block {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a : Block} (size : (B a).card = 12)
    (allLow : ∀ x ∈ B a, rank B x = 4) :
    (∀ x ∈ B a, ∑ y ∈ (B a).erase x, excess B x y = 5) ∧
    ∀ i ≠ a, (B a ∩ B i).card = 2 ∨ (B a ∩ B i).card = 3 := by
  classical
  let k := fun i => (B a ∩ B i).card
  let other := (univ : Finset Block).erase a
  let cost := fun x => ∑ y ∈ (B a).erase x, excess B x y
  have ka : k a = 12 := by simp [k,size]
  have sumK := intersection_mass B (B a)
  rw [sum_congr rfl allLow] at sumK
  change ∑ i, k i = _ at sumK
  rw [← sum_erase_add (s := univ) (f := k) (mem_univ a), ka] at sumK
  have sk : ∑ i ∈ other, k i = 36 := by simpa [size,other] using sumK
  have sq := intersection_moment B (B a) (B a)
  simp only [← pow_two] at sq
  change ∑ i, k i ^ 2 = _ at sq
  rw [← sum_erase_add (s := univ) (f := fun i => k i ^ 2) (mem_univ a),ka] at sq
  rw [sum_congr rfl (fun x hx => hit_mass_row cov hx (allLow x hx) size),
    sum_add_distrib] at sq
  change (∑ i ∈ other, k i ^ 2) + 12^2 = (∑ x ∈ B a, cost x) + _ at sq
  simp only [sum_const, size, nsmul_eq_mul] at sq
  have each (x : Point) (hx : x ∈ B a) : cost x ≤ 5 := local_excess cap cov (allLow x hx)
  have sc := sum_le_sum each
  simp only [sum_const, size, nsmul_eq_mul] at sc
  have tangent (i : Block) (_ : i ∈ other) : 5*k i ≤ (k i)^2 + 6 := by
    rcases le_or_gt (k i) 2 with h | h
    · interval_cases h' : k i <;> decide
    · nlinarith [Nat.mul_self_le_mul_self (show 0 ≤ k i - 3 by omega),
        Nat.sub_add_cancel (show 3 ≤ k i by omega)]
  have st := sum_le_sum tangent
  have cardO : other.card = 14 := by simp [other]
  simp only [← mul_sum,sk,sum_add_distrib,sum_const,cardO,nsmul_eq_mul] at st
  have sat : ∑ x ∈ B a, cost x = ∑ _x ∈ B a, (5:ℕ) := by
    simp only [sum_const,size,nsmul_eq_mul]; omega
  constructor
  · exact (sum_eq_sum_iff_of_le each).mp sat
  · have eq : ∑ i ∈ other, 5*k i = ∑ i ∈ other, ((k i)^2+6) := by
      simp only [← mul_sum,sk,sum_add_distrib,sum_const,cardO,nsmul_eq_mul]; omega
    intro i ne
    have hi := (sum_eq_sum_iff_of_le tangent).mp eq i (by simp [other,ne])
    change k i = 2 ∨ k i = 3
    rcases le_or_gt (k i) 3 with h | h
    · interval_cases h' : k i <;> simp_all
    · nlinarith [Nat.mul_le_mul (show 4 ≤ k i by omega) (show 4 ≤ k i by omega),
        Nat.zero_le ((k i - 4)^2), Nat.sub_add_cancel (show 4 ≤ k i by omega)]

private theorem no_outside_excess {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a : Block} (size : (B a).card = 12)
    (allLow : ∀ x ∈ B a, rank B x = 4) {x y : Point} (hx : x ∈ B a) (hy : y ∉ B a) :
    excess B x y = 0 := by
  have inside := (full_low_block cap cov size allLow).1 x hx
  have yx : y ≠ x := fun e => hy (e ▸ hx)
  have sub : insert y ((B a).erase x) ⊆ univ.erase x := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [yx]
    · exact mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ _⟩
  have b := sum_le_sum_of_subset (f := excess B x) sub
  rw [sum_insert (by simp [hy]), inside] at b
  have r := row_budget cap cov x
  rw [allLow x hx] at r
  omega

/-- A hypothetical cover has at most one full block consisting entirely of
rank-four points. An intersection of size three would have odd total
internal excess, although symmetric pair contributions come in twos. -/
theorem unique_full_low_block {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a b : Block}
    (sa : (B a).card = 12) (sb : (B b).card = 12)
    (la : ∀ x ∈ B a, rank B x = 4) (lb : ∀ x ∈ B b, rank B x = 4) : a = b := by
  classical
  by_contra ne
  let I := B a ∩ B b
  have total (x : Point) (hx : x ∈ I) : ∑ y ∈ I.erase x, excess B x y = 5 := by
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    rw [← (full_low_block cap cov sa la).1 x xa]
    apply sum_subset (erase_subset_erase _ inter_subset_left)
    intro y hy hnot
    have out : y ∉ B b := fun h => hnot (mem_erase.mpr ⟨(mem_erase.mp hy).1,
      mem_inter.mpr ⟨mem_of_mem_erase hy,h⟩⟩)
    exact no_outside_excess cap cov sb lb xb out
  have bound (x : Point) (hx : x ∈ I) (y : Point) : excess B x y ≤ 3 := by
    have h : hits B x y ≤ rank B x := card_le_card inter_subset_left
    rw [la x (mem_inter.mp hx).1] at h
    unfold excess
    omega
  have sym (x y : Point) : excess B x y = excess B y x := by simp [excess,hits,inter_comm]
  rcases (full_low_block cap cov sa la).2 b (Ne.symm ne) with h | h
  · obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp (show I.card = 2 from h)
    have xm : x ∈ I := by simp [eq]
    have t := total x xm
    have u := bound x xm y
    simp [eq,xy] at t
    omega
  · obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp (show I.card = 3 from h)
    have tx := total x (by simp [eq])
    have ty := total y (by simp [eq])
    have tz := total z (by simp [eq])
    simp [eq,erase_insert_of_ne,xy,xz,yz] at tx ty tz
    rw [sym y x] at ty
    rw [sym z x,sym z y] at tz
    omega

private theorem low_away_from_ten {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {G : Finset Point} (size : 10 ≤ G.card)
    (heavy : ∀ x ∈ G, 6 ≤ rank B x) {w : Point} (outside : w ∉ G) : rank B w = 4 := by
  have loww := min_rank cap cov w
  by_contra ne
  have each (x : Point) : 4 + (if x ∈ G then 2 else 0) +
      (if x = w then 1 else 0) ≤ rank B x := by
    by_cases eq : x = w
    · subst x
      simp [outside]
      omega
    · by_cases mem : x ∈ G
      · simpa [eq,mem] using heavy x mem
      · simpa [eq,mem] using min_rank cap cov x
  have h := sum_le_sum (s := univ) fun x _ => each x
  have b := sum_le_sum (s := univ) fun i _ => cap i
  simp [sum_add_distrib,total_rank] at h b
  omega

/-- Two rank-four triple partners missing the same pivot block must have
identical rows. This covers every labelled fork in that anchor branch. -/
theorem same_missing_triple_rows {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {x y z : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (rz : rank B z = 4)
    (txy : hits B x y = 3) (txz : hits B x z = 3) (yz : y ≠ z)
    {a : Block} (ax : a ∈ row B x) (ay : a ∉ row B y) (az : a ∉ row B z) :
    row B y = row B z := by
  classical
  have cap (i : Block) : (B i).card ≤ 12 := (full i).le
  obtain ⟨b,hb⟩ := triple_unique_difference ry txy
  obtain ⟨c,hc⟩ := triple_unique_difference rz txz
  have missing (p : Point) (hit : hits B x p = 3) (ap : a ∉ row B p) :
      row B x ∩ row B p = (row B x).erase a := by
    apply eq_of_subset_of_card_le
    · intro i hi
      exact mem_erase.mpr ⟨fun e => ap (e ▸ (mem_inter.mp hi).2), (mem_inter.mp hi).1⟩
    · rw [card_erase_of_mem ax]
      change rank B x - 1 ≤ hits B x p
      omega
  have same : b = c := by
    by_contra diff
    have outside (k : Block) (p : Point) (h : row B p \ row B x = {k}) :
        k ∉ row B x := (mem_sdiff.mp (h ▸ (mem_singleton_self k) : k ∈ row B p \ row B x)).2
    let G := anchorGroup B x a
    have ga : G ⊆ B a := filter_subset _ _
    have gb : G ⊆ B b := triple_group_forced cov ay hb
    have gc : G ⊆ B c := triple_group_forced cov az hc
    have big := fork_anchor_group_bound cap full cov rx txy txz yz ax
    have ay' : y ∉ B a := by simpa [row] using ay
    have az' : z ∉ B a := by simpa [row] using az
    simp only [ay',az',ite_false,add_zero] at big
    have ab : a ≠ b := fun e => outside b y hb (e ▸ ax)
    have ac : a ≠ c := fun e => outside c z hc (e ▸ ax)
    have heavy (w : Point) (hw : w ∈ G) : 6 ≤ rank B w :=
      large_twice_forced_group_rank_six cap full cov ab ac diff ga gb gc big hw
    have lowBlock (i : Block) (hi : i ∈ (row B x).erase a) (w : Point) (hw : w ∈ B i) :
        rank B w = 4 := by
      apply low_away_from_ten cap cov big heavy
      intro hwG
      have sig := (mem_filter.mp hwG).2.2
      have both : i ∈ row B w ∩ row B x := mem_inter.mpr
        ⟨by simp [row,hw],mem_of_mem_erase hi⟩
      rw [sig,mem_singleton] at both
      exact (mem_erase.mp hi).1 both
    have many : 1 < ((row B x).erase a).card := by
      rw [card_erase_of_mem ax]; change 1 < rank B x - 1; omega
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp many
    exact ij (unique_full_low_block cap cov (full i) (full j) (lowBlock i hi) (lowBlock j hj))
  have part (p : Point) : row B p = (row B x ∩ row B p) ∪ (row B p \ row B x) := by
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]; tauto
  calc
    row B y = _ := part y
    _ = (row B x ∩ row B z) ∪ (row B z \ row B x) := by
      rw [missing y txy ay,missing z txz az,hb,hc,same]
    _ = row B z := (part z).symm

/-- In the surviving same-missing form the unique residual block is
exactly the two partners together with the ten exclusive group members. -/
theorem same_missing_packed {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {x y z : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (rz : rank B z = 4)
    (txy : hits B x y = 3) (txz : hits B x z = 3) (yz : y ≠ z)
    {a : Block} (ax : a ∈ row B x) (ay : a ∉ row B y) (az : a ∉ row B z) :
    (anchorGroup B x a).card = 10 ∧ ∃ b,
      row B y \ row B x = {b} ∧ row B z \ row B x = {b} ∧
      B b = insert y (insert z (anchorGroup B x a)) := by
  classical
  have cap (i : Block) : (B i).card ≤ 12 := (full i).le
  have eq := same_missing_triple_rows full cov rx ry rz txy txz yz ax ay az
  obtain ⟨b,hb⟩ := triple_unique_difference ry txy
  have hc : row B z \ row B x = {b} := eq ▸ hb
  let G := anchorGroup B x a
  have gb : G ⊆ B b := triple_group_forced cov ay hb
  have ay' : y ∉ B a := by simpa [row] using ay
  have az' : z ∉ B a := by simpa [row] using az
  have yG : y ∉ G := fun h => ay' (mem_filter.mp h).1
  have zG : z ∉ G := fun h => az' (mem_filter.mp h).1
  have member (p : Point) (h : row B p \ row B x = {b}) : p ∈ B b := by
    have mem := (mem_sdiff.mp (h ▸ mem_singleton_self b : b ∈ row B p \ row B x)).1
    simpa [row] using mem
  have sub : insert y (insert z G) ⊆ B b :=
    insert_subset (member y hb) (insert_subset (member z hc) gb)
  have count : (insert y (insert z G)).card = G.card + 2 := by simp [yz,yG,zG]
  have small := card_le_card sub
  rw [full,count] at small
  have big := fork_anchor_group_bound cap full cov rx txy txz yz ax
  simp only [ay',az',ite_false,add_zero] at big
  change 10 ≤ G.card at big
  exact ⟨by change G.card = 10; omega, b,hb,hc,
    (eq_of_subset_of_card_le sub (by rw [full,count]; omega)).symm⟩

/-- Twenty forced high points disjoint from two full blocks are impossible.
This applies to the boundary in which two different missing anchors each
have an exclusive group of size ten. -/
theorem no_twenty_high_away_from_two {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {H : Finset Point} (size : 20 ≤ H.card)
    (high : ∀ x ∈ H, 5 ≤ rank B x) {a b : Block} (ab : a ≠ b)
    (sa : (B a).card = 12) (sb : (B b).card = 12)
    (da : Disjoint (B a) H) (db : Disjoint (B b) H) : False := by
  have away (w : Point) (out : w ∉ H) : rank B w = 4 := by
    have lo := min_rank cap cov w
    by_contra ne
    have each (x : Point) : 4 + (if x ∈ H then 1 else 0) +
        (if x = w then 1 else 0) ≤ rank B x := by
      by_cases eq : x = w
      · subst x
        simp [out]; omega
      · by_cases mem : x ∈ H
        · simpa [mem,eq] using high x mem
        · simpa [mem,eq] using min_rank cap cov x
    have h := sum_le_sum (s := univ) fun x _ => each x
    have t := sum_le_sum (s := univ) fun i _ => cap i
    simp [sum_add_distrib,total_rank] at h t
    omega
  exact ab (unique_full_low_block cap cov sa sb (fun w hw => away w (disjoint_left.mp da hw))
    (fun w hw => away w (disjoint_left.mp db hw)))

private theorem group_avoids {B : Blocks} {x : Point} {a i : Block}
    (irow : i ∈ row B x) (ia : i ≠ a) : Disjoint (B i) (anchorGroup B x a) := by
  refine disjoint_left.mpr fun w hi hg => ?_
  have sig := (mem_filter.mp hg).2.2
  have both : i ∈ row B w ∩ row B x := mem_inter.mpr ⟨by simp [row,hi],irow⟩
  rw [sig,mem_singleton] at both
  exact ia both

/-- With different missed anchors, the two forced groups together have at
most nineteen members. No canonical labels or enumerated layouts are used. -/
theorem different_missing_group_sum {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {x y z : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (rz : rank B z = 4)
    (txy : hits B x y = 3) (txz : hits B x z = 3) (yz : y ≠ z)
    {a b : Block} (ab : a ≠ b) (ax : a ∈ row B x) (bx : b ∈ row B x)
    (ay : a ∉ row B y) (bz : b ∉ row B z) :
    (anchorGroup B x a).card + (anchorGroup B x b).card ≤ 19 := by
  classical
  have cap (i : Block) : (B i).card ≤ 12 := (full i).le
  have high (p : Point) (r : rank B p = 4) (hit : hits B x p = 3) (i : Block)
      (ix : i ∈ row B x) (ip : i ∉ row B p) (big : 7 ≤ (anchorGroup B x i).card) :
      ∀ w ∈ anchorGroup B x i, 5 ≤ rank B w := by
    obtain ⟨j,hj⟩ := triple_unique_difference r hit
    have jx := (mem_sdiff.mp (hj ▸ mem_singleton_self j : j ∈ row B p \ row B x)).2
    have ij : i ≠ j := fun e => jx (e ▸ ix)
    exact fun _ hw => large_forced_group_rank_five cap full cov ij
      (filter_subset _ _) (triple_group_forced cov ip hj) big hw
  have ga := fork_anchor_group_bound cap full cov rx txy txz yz ax
  have gb := fork_anchor_group_bound cap full cov rx txy txz yz bx
  have lower (n : ℕ) (p q : Prop) [Decidable p] [Decidable q]
      (h : 10 ≤ n + (if p then 1 else 0) + (if q then 1 else 0)) : 7 ≤ n := by
    split at h <;> split at h <;> omega
  have hA := high y ry txy a ax ay (lower _ _ _ ga)
  have hB := high z rz txz b bx bz (lower _ _ _ gb)
  let T := ((row B x).erase a).erase b
  have bmem : b ∈ (row B x).erase a := mem_erase.mpr ⟨ab.symm,bx⟩
  have many : 1 < T.card := by
    simp only [T,card_erase_of_mem bmem,card_erase_of_mem ax]
    change 1 < rank B x - 1 - 1; omega
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp many
  let H := anchorGroup B x a ∪ anchorGroup B x b
  have dis : Disjoint (anchorGroup B x a) (anchorGroup B x b) :=
    (group_avoids ax ab).mono_left (filter_subset _ _)
  have dc (k : Block) (hk : k ∈ T) : Disjoint (B k) H := by
    have ka := mem_erase.mp (mem_of_mem_erase hk)
    exact disjoint_union_right.mpr ⟨group_avoids ka.2 ka.1,
      group_avoids ka.2 (mem_erase.mp hk).1⟩
  by_contra! large
  have size : 20 ≤ H.card := by
    rw [show H.card = _ from card_union_of_disjoint dis]; omega
  exact no_twenty_high_away_from_two cap cov size (fun w hw =>
    (mem_union.mp hw).elim (hA w) (hB w)) ij (full i) (full j) (dc i hi) (dc j hj)

/-- The genuine remaining disjunction for a padded counterexample. Each
forced group in its second branch has size at least nine, and their total
size is at most nineteen. -/
def remainingForkCases (B : Blocks) : Prop :=
  (∃ x ∈ low B, ∃ y ∈ (low B).erase x, row B x = row B y) ∨
  ∃ x ∈ low B, ∃ y ∈ (low B).erase x, ∃ z ∈ (low B).erase x,
    y ≠ z ∧ hits B x y = 3 ∧ hits B x z = 3 ∧
    ∃ a ∈ row B x, ∃ b ∈ row B x, a ≠ b ∧ a ∉ row B y ∧ b ∉ row B z ∧
      9 ≤ (anchorGroup B x a).card ∧ 9 ≤ (anchorGroup B x b).card ∧
      (anchorGroup B x a).card + (anchorGroup B x b).card ≤ 19

theorem full_cover_remaining_cases {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : remainingForkCases B := by
  classical
  have cap (i : Block) : (B i).card ≤ 12 := (full i).le
  rcases duplicate_or_fork cap cov with dup | ⟨x,hx,y,hy,z,hz,yz,txy,txz⟩
  · exact Or.inl dup
  have rx := (mem_filter.mp hx).2
  have ry := (mem_filter.mp (mem_of_mem_erase hy)).2
  have rz := (mem_filter.mp (mem_of_mem_erase hz)).2
  have missing (p : Point) (h : hits B x p = 3) : ∃ a ∈ row B x, a ∉ row B p := by
    obtain ⟨a,ha⟩ := triple_unique_difference rx
      (show hits B p x = 3 by simpa [hits,inter_comm] using h)
    exact ⟨a,mem_sdiff.mp (ha ▸ mem_singleton_self a : a ∈ row B x \ row B p)⟩
  obtain ⟨a,ax,ay⟩ := missing y txy
  obtain ⟨b,bx,bz⟩ := missing z txz
  by_cases ab : a = b
  · subst b
    exact Or.inl ⟨y,mem_of_mem_erase hy,z,mem_erase.mpr ⟨yz.symm,mem_of_mem_erase hz⟩,
      same_missing_triple_rows full cov rx ry rz txy txz yz ax ay bz⟩
  · have ba := fork_anchor_group_bound cap full cov rx txy txz yz ax
    have bb := fork_anchor_group_bound cap full cov rx txy txz yz bx
    have nay : y ∉ B a := by simpa [row] using ay
    have nbz : z ∉ B b := by simpa [row] using bz
    simp only [nay,ite_false,add_zero] at ba
    simp only [nbz,ite_false,add_zero] at bb
    exact Or.inr ⟨x,hx,y,hy,z,hz,yz,txy,txz,a,ax,b,bx,ab,ay,bz,
      by split at ba <;> omega, by split at bb <;> omega,
      different_missing_group_sum full cov rx ry rz txy txz yz ab ax bx ay bz⟩

theorem feasible_remaining_cases : Feasible 40 12 15 ↔
    ∃ B : Blocks, (∀ i, (B i).card = 12) ∧ L14.CoversPairs B ∧ remainingForkCases B := by
  constructor
  · intro h
    obtain ⟨B,full,cov⟩ := (feasible_iff_exact (by decide : 12 ≤ 40)).mp h
    exact ⟨B,full,cov,full_cover_remaining_cases full cov⟩
  · rintro ⟨B,full,cov,_⟩
    exact ⟨B,fun i => (full i).le,cov⟩

#print axioms feasible_remaining_cases
#print axioms different_missing_group_sum
#print axioms no_twenty_high_away_from_two
#print axioms same_missing_packed
#print axioms same_missing_triple_rows
#print axioms full_low_block
#print axioms unique_full_low_block
theorem low_anchor_moment {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a : Block} (size : (B a).card = 12)
    {S : Finset Point} (sub : S ⊆ B a) (lo : ∀ x ∈ S, rank B x = 4) :
    ∑ i, (S ∩ B i).card * (B a ∩ B i).card ≤ 20*S.card := by
  rw [intersection_moment]
  have bound (x : Point) (hx : x ∈ S) : ∑ y ∈ B a, hits B x y ≤ 20 := by
    rw [hit_mass_row cov (sub hx) (lo x hx) size]
    have h := local_excess (A := B a) cap cov (lo x hx)
    omega
  simpa [mul_comm] using sum_le_sum bound

end CoverForty.Incidence
