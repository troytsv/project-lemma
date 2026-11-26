import Incidence
import DoubledLinear

/-! The eleven-line obstruction for an arbitrary pair cover. -/

namespace CoverForty.ElevenCore

open Finset Incidence

private abbrev Line := Fin 11

private def pencil (L : Line → Finset Block) (i : Block) : Finset Line :=
  univ.filter fun j => i ∈ L j

private def occupied (L : Line → Finset Block) : Finset Block :=
  univ.biUnion L

private theorem mem_pencil {L : Line → Finset Block} {i : Block} {j : Line} :
    j ∈ pencil L i ↔ i ∈ L j := by simp [pencil]

private theorem mem_occupied {L : Line → Finset Block} {i : Block} :
    i ∈ occupied L ↔ ∃ j, i ∈ L j := by simp [occupied]

private theorem unique_intersection {L : Line → Finset Block}
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) {j k : Line} (hjk : j ≠ k)
    {a b : Block} (ha : a ∈ L j) (ha' : a ∈ L k) (hb : b ∈ L j) (hb' : b ∈ L k) : a = b :=
  card_le_one.mp (linear j k hjk).le a (mem_inter.mpr ⟨ha,ha'⟩) b (mem_inter.mpr ⟨hb,hb'⟩)

private theorem remainder_disjoint (L : Line → Finset Block)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (i : Block) :
    (↑(pencil L i) : Set Line).PairwiseDisjoint (fun j => (L j).erase i) := by
  intro j hj k hk hjk
  apply disjoint_left.mpr
  intro a ha hb
  exact (mem_erase.mp ha).1 (unique_intersection linear hjk
    (mem_erase.mp ha).2 (mem_erase.mp hb).2 (mem_pencil.mp hj) (mem_pencil.mp hk))

private theorem pencil_le_four (L : Line → Finset Block)
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (i : Block) :
    (pencil L i).card ≤ 4 := by
  by_cases missing : ∃ j, i ∉ L j
  · obtain ⟨j, hj⟩ := missing
    let pieces (k : Line) := L k ∩ L j
    have disjoint : (↑(pencil L i) : Set Line).PairwiseDisjoint pieces := by
      intro k hk l hl hkl
      apply disjoint_left.mpr
      intro a ha hb
      have eq := unique_intersection linear hkl (mem_inter.mp ha).1 (mem_inter.mp hb).1
        (mem_pencil.mp hk) (mem_pencil.mp hl)
      exact hj (eq ▸ (mem_inter.mp ha).2)
    have low : ((pencil L i).biUnion pieces).card = (pencil L i).card := by
      rw [card_biUnion disjoint]
      trans ∑ _k ∈ pencil L i, 1
      · apply sum_congr rfl
        intro k hk
        exact linear k j (fun eq => hj (eq ▸ mem_pencil.mp hk))
      · simp
    have hsub : (pencil L i).biUnion pieces ⊆ L j := by
      intro a ha
      obtain ⟨_, _, h⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp h).2
    rw [← low, ← four j]
    exact card_le_card hsub
  · have all : pencil L i = univ := by
      apply eq_univ_of_forall
      intro j
      exact mem_pencil.mpr (by_contra fun hj => missing ⟨j,hj⟩)
    have tooMany : ((pencil L i).biUnion (fun j => (L j).erase i)).card = 33 := by
      rw [card_biUnion (remainder_disjoint L linear i)]
      trans ∑ _j ∈ pencil L i, 3
      · apply sum_congr rfl
        intro j hj
        simp [card_erase_of_mem (mem_pencil.mp hj), four]
      · simp [all]
    have bound := card_le_univ ((pencil L i).biUnion (fun j => (L j).erase i))
    simp [tooMany] at bound

private theorem line_sum (L : Line → Finset Block)
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (j : Line) :
    ∑ i ∈ L j, (pencil L i).card = 14 := by
  let parts (i : Block) := (pencil L i).erase j
  have disjoint : (↑(L j) : Set Block).PairwiseDisjoint parts := by
    intro i hi k hk hik
    apply disjoint_left.mpr
    intro l hl hl'
    have h := (mem_erase.mp hl).1
    exact hik (unique_intersection linear h
      (mem_pencil.mp (mem_erase.mp hl).2) hi
      (mem_pencil.mp (mem_erase.mp hl').2) hk)
  have union : (L j).biUnion parts = univ.erase j := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
      exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩
    · intro hk
      have hn := (mem_erase.mp hk).1
      have positive : 0 < (L j ∩ L k).card := by simp [linear j k hn.symm]
      obtain ⟨i, hi⟩ := card_pos.mp positive
      exact mem_biUnion.mpr ⟨i, (mem_inter.mp hi).1,
        mem_erase.mpr ⟨hn, mem_pencil.mpr (mem_inter.mp hi).2⟩⟩
  have others : ∑ i ∈ L j, (parts i).card = 10 := by
    rw [← card_biUnion disjoint, union]
    simp
  have term (i : Block) (hi : i ∈ L j) : (pencil L i).card = (parts i).card + 1 := by
    have mem := mem_pencil.mpr hi
    have positive : 0 < (pencil L i).card := card_pos.mpr ⟨j, mem⟩
    rw [show (parts i).card = (pencil L i).card - 1 from card_erase_of_mem mem]
    omega
  calc
    ∑ i ∈ L j, (pencil L i).card = ∑ i ∈ L j, ((parts i).card + 1) := sum_congr rfl term
    _ = 14 := by simp [sum_add_distrib, others, four]

private theorem degree_ge_two (L : Line → Finset Block) (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) {i : Block}
    (hi : i ∈ occupied L) : 2 ≤ (pencil L i).card := by
  obtain ⟨j,hij⟩ := mem_occupied.mp hi
  have bound := sum_le_sum (s := (L j).erase i) fun k _ => pencil_le_four L four linear k
  have split := sum_erase_add (s := L j) (f := fun k => (pencil L k).card) hij
  have total := line_sum L four linear j
  simp [card_erase_of_mem hij, four] at bound
  omega

private theorem double_count (L : Line → Finset Block) (w : Block → ℕ) :
    ∑ i, (pencil L i).card * w i = ∑ j, ∑ i ∈ L j, w i := by
  simp only [pencil, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp



private theorem occupied_count (L : Line → Finset Block) (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) : (occupied L).card = 13 := by
  let d (i : Block) := (pencil L i).card
  let tag (k : ℕ) (i : Block) : ℕ := if d i = k then 1 else 0
  have first : ∑ i, d i = 44 := by simpa [d, four] using double_count L (fun _ => 1)
  have second : ∑ i, d i * d i = 154 := by
    simpa [d, line_sum L four linear] using double_count L d
  have each (i : Block) : d i = 0 ∨ d i = 2 ∨ d i = 3 ∨ d i = 4 := by
    have h := pencil_le_four L four linear i
    by_cases hi : i ∈ occupied L
    · have := degree_ge_two L four linear hi
      change 2 ≤ d i at this
      change d i ≤ 4 at h
      omega
    · left
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hi (mem_occupied.mpr ⟨j, mem_pencil.mp hj⟩)
  have on (i : Block) : i ∈ occupied L ↔ d i ≠ 0 := by
    constructor
    · intro hm
      have h := degree_ge_two L four linear hm
      exact Nat.ne_of_gt (by exact h.trans_lt' (by decide))
    · intro h
      obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact mem_occupied.mpr ⟨j, mem_pencil.mp hj⟩
  have f (i : Block) : d i = 2 * tag 2 i + 3 * tag 3 i + 4 * tag 4 i := by
    rcases each i with h | h | h | h <;> simp [tag, h]
  have g (i : Block) : d i * d i = 4 * tag 2 i + 9 * tag 3 i + 16 * tag 4 i := by
    rcases each i with h | h | h | h <;> simp [tag, h]
  have h (i : Block) : (if i ∈ occupied L then 1 else 0 : ℕ) = tag 2 i + tag 3 i + tag 4 i := by
    rcases each i with h | h | h | h <;> simp [tag, on, h]
  simp_rw [f, sum_add_distrib, ← mul_sum] at first
  rw [show (∑ i, d i * d i) = ∑ i, (4 * tag 2 i + 9 * tag 3 i + 16 * tag 4 i) from sum_congr rfl (fun i _ => g i)] at second
  simp_rw [sum_add_distrib, ← mul_sum] at second
  have count : (occupied L).card = ∑ i, (tag 2 i + tag 3 i + tag 4 i) := by
    rw [← show univ.filter (fun i => i ∈ occupied L) = occupied L by simp]
    rw [card_filter]
    exact sum_congr rfl (fun i _ => h i)
  simp_rw [sum_add_distrib] at count
  omega

private theorem collinear_of_degree_four (L : Line → Finset Block) (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) {i k : Block}
    (di : (pencil L i).card = 4) (hk : k ∈ occupied L) (hne : i ≠ k) :
    (pencil L i ∩ pencil L k).Nonempty := by
  let around := (pencil L i).biUnion (fun j => (L j).erase i)
  have count : around.card = 12 := by
    rw [show around.card = ∑ j ∈ pencil L i, ((L j).erase i).card from
      card_biUnion (remainder_disjoint L linear i)]
    trans ∑ _j ∈ pencil L i, 3
    · apply sum_congr rfl
      intro j hj
      simp [card_erase_of_mem (mem_pencil.mp hj), four]
    · simp [di]
  have sub : around ⊆ (occupied L).erase i := by
    intro b hb
    obtain ⟨j, _, hb'⟩ := mem_biUnion.mp hb
    exact mem_erase.mpr ⟨(mem_erase.mp hb').1, mem_occupied.mpr ⟨j, (mem_erase.mp hb').2⟩⟩
  have hi : i ∈ occupied L := by
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (pencil L i).card by simp [di])
    exact mem_occupied.mpr ⟨j, mem_pencil.mp hj⟩
  have eq : around = (occupied L).erase i :=
    eq_of_subset_of_card_le sub (by simp [count, card_erase_of_mem hi, occupied_count L four linear])
  have kin : k ∈ around := eq.symm ▸ mem_erase.mpr ⟨hne.symm, hk⟩
  obtain ⟨j, hj, hkj⟩ := mem_biUnion.mp kin
  exact ⟨j, mem_inter.mpr ⟨hj, mem_pencil.mpr (mem_erase.mp hkj).2⟩⟩



private theorem three_pencils (L : Line → Finset Block) (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1)
    (a b c : Block) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ((pencil L a ∪ pencil L b) ∪ pencil L c).card ≤ 10 := by
  have degree (i : Block) := pencil_le_four L four linear i
  have gain (i k l : Block) (ik : i ≠ k) (il : i ≠ l)
      (di : (pencil L i).card = 4) (dk : (pencil L k).card = 4) :
      ((pencil L i ∪ pencil L k) ∪ pencil L l).card ≤ 10 := by
    have occupied_of_pos (i : Block) (positive : 0 < (pencil L i).card) : i ∈ occupied L := by
      obtain ⟨j, hj⟩ := card_pos.mp positive
      exact mem_occupied.mpr ⟨j, mem_pencil.mp hj⟩
    have shared := collinear_of_degree_four L four linear di
      (occupied_of_pos k (by omega)) ik
    have pair := card_union_add_card_inter (pencil L i) (pencil L k)
    have hpos := card_pos.mpr shared
    have pairBound : (pencil L i ∪ pencil L k).card ≤ 7 := by omega
    have total := card_union_add_card_inter (pencil L i ∪ pencil L k) (pencil L l)
    have dl := degree l
    by_cases full : (pencil L l).card = 4
    · obtain ⟨j, hj⟩ := collinear_of_degree_four L four linear di
        (occupied_of_pos l (by omega)) il
      have hmore : 0 < ((pencil L i ∪ pencil L k) ∩ pencil L l).card :=
        card_pos.mpr ⟨j, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hj).1, (mem_inter.mp hj).2⟩⟩
      omega
    · omega
  have da := degree a
  have db := degree b
  have dc := degree c
  by_cases total : (pencil L a).card + (pencil L b).card + (pencil L c).card ≤ 10
  · exact ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le (pencil L a) (pencil L b)) _)).trans total
  by_cases ha : (pencil L a).card = 4
  · by_cases hb : (pencil L b).card = 4
    · exact gain a b c ab ac ha hb
    · simpa only [union_assoc, union_left_comm, union_comm] using
        gain a c b ac ab ha (by omega)
  · simpa only [union_assoc, union_left_comm, union_comm] using
      gain b c a bc ab.symm (by omega) (by omega)

private theorem rank_in_occupied (L : Line → Finset Block) (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (R : Finset Block)
    (meets : ∀ j, (R ∩ L j).Nonempty) : 4 ≤ (R ∩ occupied L).card := by
  by_contra! h
  obtain ⟨T, sub, card⟩ := (R ∩ occupied L).exists_superset_card_eq (n := 3) (by omega) (by decide)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp card
  have all : (pencil L a ∪ pencil L b) ∪ pencil L c = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨i, hi⟩ := meets j
    have hit : i ∈ (R ∩ occupied L) := mem_inter.mpr
      ⟨(mem_inter.mp hi).1, mem_occupied.mpr ⟨j, (mem_inter.mp hi).2⟩⟩
    have ht := sub hit
    have hj := mem_pencil.mpr (mem_inter.mp hi).2
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [hj]
  have bound := three_pencils L four linear a b c ab ac bc
  simp [all] at bound

/-- Even one physical occurrence of each of eleven pairwise linearly intersecting
four-types is impossible in an admissible fifteen-block cover of forty points. -/
theorem no_eleven_linear_four_rows {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x : Fin 11 → Point)
    (four : ∀ j, rank B (x j) = 4) (linear : ∀ j k, j ≠ k → hits B (x j) (x k) = 1) :
    False := by
  let L (j : Line) := row B (x j)
  have haveFour : ∀ j, (L j).card = 4 := four
  have haveLinear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1 := linear
  have enough (y : Point) : 4 ≤ (row B y ∩ occupied L).card := by
    apply rank_in_occupied L haveFour haveLinear
    intro j
    exact card_pos.mp (positive_hits cover y (x j))
  have eq (y : Point) :
      (row B y ∩ occupied L).card = ∑ i ∈ occupied L, if y ∈ B i then 1 else 0 := by
    rw [← sum_filter]
    have set : (occupied L).filter (fun i => y ∈ B i) = row B y ∩ occupied L := by
      ext i
      simp [row, and_comm]
    simp [set]
  have count : ∑ y, (row B y ∩ occupied L).card = ∑ i ∈ occupied L, (B i).card := by
    simp_rw [eq]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  have low := sum_le_sum (s := (univ : Finset Point)) fun y _ => enough y
  have high := sum_le_sum (s := occupied L) fun i _ => cap i
  simp [count] at low
  simp [occupied_count L haveFour haveLinear] at high
  omega

#print axioms no_eleven_linear_four_rows

/-- The distinct rank-four patterns with at least two physical occurrences. -/
noncomputable def doubledTypes (B : Blocks) : Finset (Finset Block) := by
  classical
  exact univ.powerset.filter fun T =>
    T.card = 4 ∧ ∃ p q : Point, p ≠ q ∧ row B p = T ∧ row B q = T

theorem mem_doubledTypes {B : Blocks} {T : Finset Block} :
    T ∈ doubledTypes B ↔
      T.card = 4 ∧ ∃ p q : Point, p ≠ q ∧ row B p = T ∧ row B q = T := by
  classical
  simp [doubledTypes]

/-- An admissible fifteen-block covering has at most ten doubled four-types. -/
theorem doubled_types_le_ten {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : (doubledTypes B).card ≤ 10 := by
  classical
  by_contra! h
  obtain ⟨S, sub, count⟩ := exists_subset_card_eq (s := doubledTypes B) (n := 11) (by omega)
  let e : Fin 11 ≃ S := (Fintype.equivFinOfCardEq (by simpa using count)).symm
  have rows (j : Fin 11) :=
    mem_doubledTypes.mp (sub (e j).property)
  choose p q distinct first second using fun j => (rows j).2
  have size (j : Fin 11) : rank B (p j) = 4 := by
    unfold rank
    rw [first]
    exact (rows j).1
  apply no_eleven_linear_four_rows cap cover p size
  intro j k hne
  have different : row B (p j) ≠ row B (p k) := by
    rw [first, first]
    intro eq
    exact hne (e.injective (Subtype.ext eq))
  exact doubled_rank_four_linear cap cover (p j) (q j) (p k) (q k)
    (size j) (size k) (distinct j) (distinct k) ((second j).trans (first j).symm)
    ((second k).trans (first k).symm) different

#print axioms doubled_types_le_ten

end CoverForty.ElevenCore
