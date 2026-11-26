import ForkPressure
import ElevenCore
import PackedGroup
import FiberCount

/-! Rank-five restrictions when precisely one rank-four membership type is doubled. -/
namespace CoverForty.Incidence
open Finset

private def overlapSum (B : Blocks) (S : Finset Point) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, bonus B x y

private theorem insert_overlap (B : Blocks) {S : Finset Point} {p : Point} (out : p ∉ S) :
    overlapSum B (insert p S) = overlapSum B S + 2 * ∑ x ∈ S, bonus B p x := by
  have inside (x : Point) (hx : x ∈ S) :
      ∑ y ∈ (insert p S).erase x, bonus B x y = bonus B p x + ∑ y ∈ S.erase x, bonus B x y := by
    have ne : x ≠ p := fun e => out (e ▸ hx)
    rw [erase_insert_of_ne ne.symm, sum_insert (by simp [out])]
    congr 1
    simp [bonus,excess,hits,inter_comm]
  unfold overlapSum
  rw [sum_insert out,erase_insert out,sum_congr rfl inside,sum_add_distrib]
  omega

private theorem four_dvd_overlap (B : Blocks) (S : Finset Point) : 4 ∣ overlapSum B S := by
  induction S using Finset.induction_on with
  | empty => simp [overlapSum]
  | @insert p S out ih =>
    rw [insert_overlap B out]
    have even (x : Point) (_ : x ∈ S) : 2 ∣ bonus B p x := by
      unfold bonus; split <;> split <;> decide
    obtain ⟨k,hk⟩ := Finset.dvd_sum even
    obtain ⟨j,hj⟩ := ih
    exact ⟨j+k,by omega⟩

/-- Removing one copy of the unique doubled type leaves a set whose
membership rows are all distinct. -/
private theorem erase_single_double {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    ∃ p ∈ low B, ∃ q : Point, p ≠ q ∧ row B p = row B q ∧
      Set.InjOn (row B) ((low B).erase p : Finset Point) := by
  obtain ⟨T,only⟩ := card_eq_one.mp one
  have inT : T ∈ ElevenCore.doubledTypes B := only ▸ mem_singleton_self _
  obtain ⟨four,p,q,pq,pr,qr⟩ := ElevenCore.mem_doubledTypes.mp inT
  have rp : rank B p = 4 := by simpa [rank,pr] using four
  let F := univ.filter (fun y => row B y = row B p)
  have pm : p ∈ F := by simp [F]
  have bound : F.card ≤ 2 := multiplicity_le_two cap cov p rp
  have remaining : (F.erase p).card ≤ 1 := by rw [card_erase_of_mem pm]; omega
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,rp⟩,q,pq,pr.trans qr.symm,?_⟩
  intro x hx y hy same
  by_contra ne
  have rx := (mem_filter.mp (mem_of_mem_erase hx)).2
  have tmem : row B x ∈ ElevenCore.doubledTypes B :=
    ElevenCore.mem_doubledTypes.mpr ⟨rx,x,y,ne,rfl,same.symm⟩
  rw [only,mem_singleton] at tmem
  have xf : x ∈ F.erase p := mem_erase.mpr ⟨(mem_erase.mp hx).1,by simp [F,tmem,pr]⟩
  have yf : y ∈ F.erase p := mem_erase.mpr ⟨(mem_erase.mp hy).1,by simp [F,← same,tmem,pr]⟩
  exact ne (card_le_one.mp remaining _ xf _ yf)

/-- In a set with distinct low rows, each pivot has at most one
triple-overlap partner and at most one equal row. -/
private theorem partner_charge {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (sub : S ⊆ low B)
    (inj : Set.InjOn (row B) S) {p : Point} (rp : rank B p = 4) :
    ∑ y ∈ S, bonus B p y ≤ (if ∃ y ∈ S, hits B p y = 3 then 2 else 0) +
      6 * (S.filter (fun y => row B y = row B p)).card := by
  have rk (y : Point) (hy : y ∈ S) := (mem_filter.mp (sub hy)).2
  have triple : (S.filter (fun y => hits B p y = 3)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨ys,ey⟩ := mem_filter.mp hy
    obtain ⟨zs,ez⟩ := mem_filter.mp hz
    exact inj ys zs (triple_partners_equal full cov rp (rk y ys) (rk z zs) ey ez)
  have term (y : Point) (hy : y ∈ S) : bonus B p y =
      (if hits B p y = 3 then 2 else 0) + (if row B y = row B p then 6 else 0) := by
    have pos := positive_hits cov p y
    have eq := hits_eq_iff_rows_eq (rk y hy) rp
    rw [hits, inter_comm, ← hits] at eq
    have a : excess B p y = 2 ↔ hits B p y = 3 := by unfold excess; omega
    have b : excess B p y = 3 ↔ hits B p y = 4 := by unfold excess; omega
    simp only [bonus,a,b,eq]
  rw [sum_congr rfl term,sum_add_distrib,← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  split_ifs with h
  · omega
  · have empty : S.filter (fun y => hits B p y = 3) = ∅ := by
      ext y; simp; exact fun hy ht => h ⟨y,hy,ht⟩
    simp [empty,Nat.mul_comm]

private theorem one_double_bonus_geometry {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    totalBonus B ≤ 2*(low B).card + 14 ∧
    (totalBonus B ≤ 2*(low B).card + 10 ∨
      ∃ p q z : Point, p ∈ low B ∧ z ∈ low B ∧ p ≠ q ∧ row B p = row B q ∧ hits B p z = 3) := by
  obtain ⟨p,hp,q,pq,same,inj⟩ := erase_single_double (fun i => (full i).le) cov one
  let S := (low B).erase p
  have out : p ∉ S := notMem_erase _ _
  have sub : S ⊆ low B := erase_subset _ _
  have cc := card_erase_add_one hp
  have twin : (S.filter (fun y => row B y = row B p)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have pbound := partner_charge full cov sub inj (mem_filter.mp hp).2
  have all (x : Point) (hx : x ∈ S) : ∑ y ∈ S.erase x, bonus B x y ≤ 2 := by
    have c := partner_charge full cov ((erase_subset _ _).trans sub)
      (inj.mono (show (S.erase x : Set Point) ⊆ S from erase_subset _ _)) (mem_filter.mp (sub hx)).2
    have empty : (S.erase x).filter (fun y => row B y = row B x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ys,eq⟩ := mem_filter.mp hy
      exact (mem_erase.mp ys).1 (inj (mem_of_mem_erase ys) hx eq)
    simp only [empty,card_empty,Nat.mul_zero,Nat.add_zero] at c
    split_ifs at c <;> omega
  have sumb := sum_le_sum all
  change overlapSum B S ≤ _ at sumb
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sumb
  have join := insert_overlap B out
  have ins : insert p S = low B := insert_erase hp
  rw [ins] at join
  change S.card + 1 = _ at cc
  change overlapSum B (low B) ≤ _ ∧ (overlapSum B (low B) ≤ _ ∨ _)
  split_ifs at pbound with t
  · obtain ⟨z,hz,hit⟩ := t
    exact ⟨by omega, Or.inr ⟨p,q,z,hp,sub hz,pq,same,hit⟩⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

theorem one_double_bonus {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    totalBonus B ≤ 2*(low B).card + 14 ∧ 4 ∣ totalBonus B :=
  ⟨(one_double_bonus_geometry full cov one).1, four_dvd_overlap B (low B)⟩

/-- In the one-double branch the low population has only two possibilities.
Every selection of the guaranteed number of five-rows carries a large
number of ordered equal pairs. -/
theorem one_double_populations {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    ((low B).card = 20 ∨ (low B).card = 21) ∧
    ∀ H ⊆ five B, H.card = 60 - 2*(low B).card →
      (if (low B).card = 20 then 20 else 50) ≤ twinPairs B H := by
  have cap (i : Block) := (full i).le
  obtain ⟨qmax,div⟩ := one_double_bonus full cov one
  have lower := population_bonus_bound cap cov
  have lo := (population cap cov).1
  have small : (low B).card < 22 := by
    by_contra! ge
    simp only [ge,ite_true] at lower
    omega
  have cases : (low B).card = 20 ∨ (low B).card = 21 := by omega
  refine ⟨cases,?_⟩
  intro H sub size
  have frame := twin_frame cap cov H (fun _ hy => (mem_filter.mp (sub hy)).2)
  dsimp only at frame
  rcases cases with n | n
  · have t : H.card = 20 := by omega
    have q : (totalBonus B : ℝ) ≤ 52 := by exact_mod_cast (show totalBonus B ≤ 52 by omega)
    rw [n,t] at frame
    simp only [n,ite_true]
    by_contra! fail
    have r : (twinPairs B H : ℝ) ≤ 19 := by exact_mod_cast (show twinPairs B H ≤ 19 by omega)
    norm_num at frame
    linarith
  · have t : H.card = 18 := by omega
    have q : (totalBonus B : ℝ) ≤ 56 := by exact_mod_cast (show totalBonus B ≤ 56 by omega)
    rw [n,t] at frame
    simp only [n,show ¬ (21:ℕ)=20 by decide,ite_false]
    by_contra! fail
    have r : (twinPairs B H : ℝ) ≤ 49 := by exact_mod_cast (show twinPairs B H ≤ 49 by omega)
    norm_num at frame
    linarith

/-- A five-row spends four units of its sixteen units of excess on each twin. -/
theorem five_other_copies {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x : Point} (rx : rank B x = 5) (H : Finset Point) :
    ((H.erase x).filter (fun y => row B y = row B x)).card ≤ 4 := by
  let S := (H.erase x).filter (fun y => row B y = row B x)
  have sub : S ⊆ univ.erase x := fun _ hy =>
    mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hy).1).1, mem_univ _⟩
  have cost : S.card * 4 ≤ ∑ y ∈ univ.erase x, excess B x y := calc
    S.card * 4 = ∑ _y ∈ S, 4 := by simp
    _ = ∑ y ∈ S, excess B x y := by
      apply sum_congr rfl
      intro y hy
      have same := (mem_filter.mp hy).2
      change (row B x).card = 5 at rx
      simp [excess,hits,same,rx]
    _ ≤ _ := sum_le_sum_of_subset sub
  have budget := row_budget cap cov x
  change S.card ≤ 4
  omega

theorem count_twins (B : Blocks) (H : Finset Point) :
    twinPairs B H = ∑ x ∈ H, ((H.erase x).filter (fun y => row B y = row B x)).card := by
  unfold twinPairs
  apply sum_congr rfl
  intro x _
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : row B x = row B y
  · simp [h]
  · simp [h,Ne.symm h]

theorem one_double_forced_triple {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1)
    (n : (low B).card = 21) :
    ∃ p q z : Point, p ∈ low B ∧ z ∈ low B ∧ p ≠ q ∧ row B p = row B q ∧ hits B p z = 3 := by
  rcases (one_double_bonus_geometry full cov one).2 with small | triple
  · have cap (i : Block) := (full i).le
    have pop := (population cap cov).2
    obtain ⟨H,sub,size⟩ := exists_subset_card_eq (s := five B) (show 18 ≤ (five B).card by omega)
    have bound := sum_le_sum (s := H) (fun x hx => five_other_copies cap cov (mem_filter.mp (sub hx)).2 H)
    rw [← count_twins] at bound
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,size] at bound
    have fr := twin_frame cap cov H (fun _ hy => (mem_filter.mp (sub hy)).2)
    dsimp only at fr
    rw [n,size] at fr
    have q : (totalBonus B : ℝ) ≤ 52 := by exact_mod_cast (show totalBonus B ≤ 52 by omega)
    have r : (twinPairs B H : ℝ) ≤ 72 := by exact_mod_cast (show twinPairs B H ≤ 72 by omega)
    norm_num at fr
    exfalso
    linarith
  · exact triple

private theorem fiber_off_row (B : Blocks) (H : Finset Point) (x : Point) :
    (FiberCount.fiber H (row B) x).erase x = (H.erase x).filter (fun y => row B y = row B x) := by
  ext y
  simp [FiberCount.fiber,and_assoc]

private theorem ordered_row_twins (B : Blocks) (H : Finset Point) :
    FiberCount.orderedTwins H (row B) = twinPairs B H := by
  rw [count_twins]
  unfold FiberCount.orderedTwins
  simp only [fiber_off_row]

/-- The twenty-one-low case forces ten high points in a common pair of blocks.
At most nine selected points can belong to fibers of size at least four. -/
theorem one_double_twenty {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    (low B).card = 20 := by
  have cap (i : Block) := (full i).le
  obtain ⟨cases,pressure⟩ := one_double_populations full cov one
  rcases cases with done | n
  · exact done
  exfalso
  obtain ⟨p,q,z,hp,hz,pq,eq,hit⟩ := one_double_forced_triple full cov one n
  have flip : hits B z p = 3 := by simpa [hits,inter_comm] using hit
  obtain ⟨G,gcard,high,limited⟩ := packed_group_of_twins full cov
    (mem_filter.mp hz).2 (mem_filter.mp hp).2 pq eq flip
  have pop := (population cap cov).2
  obtain ⟨H,sub,size⟩ := exists_subset_card_eq (s := five B) (show 18 ≤ (five B).card by omega)
  let E := H.filter (fun x => 4 ≤ (FiberCount.fiber H (row B) x).card)
  have counts (x : Point) (hx : x ∈ H) :
      ((H.erase x).filter (fun y => row B y = row B x)).card + 1 =
        (FiberCount.fiber H (row B) x).card := by
    rw [← fiber_off_row]
    apply card_erase_add_one
    simp [FiberCount.fiber,hx]
  have both : Disjoint (low B) G := by
    apply disjoint_left.mpr
    intro x xl xg
    have := high x xg
    have := (mem_filter.mp xl).2
    omega
  have sep : Disjoint (low B ∪ G) E := by
    apply disjoint_left.mpr
    intro x xu xe
    obtain ⟨xh,heavy⟩ := mem_filter.mp xe
    rcases mem_union.mp xu with xl | xg
    · have := (mem_filter.mp xl).2
      have := (mem_filter.mp (sub xh)).2
      omega
    · have := limited H sub x (mem_inter.mpr ⟨xg,xh⟩)
      have := counts x xh
      omega
  have allcard := card_le_card (subset_univ (low B ∪ G ∪ E))
  rw [card_union_of_disjoint sep,card_union_of_disjoint both,n,gcard] at allcard
  have universeSize : (univ : Finset Point).card = 40 := by decide
  rw [universeSize] at allcard
  have maxfive (x : Point) (hx : x ∈ H) : (FiberCount.fiber H (row B) x).card ≤ 5 := by
    have := counts x hx
    have := five_other_copies cap cov (mem_filter.mp (sub hx)).2 H
    omega
  have r := pressure H sub (by omega)
  rw [n] at r
  norm_num at r
  have lower : 50 ≤ FiberCount.orderedTwins H (row B) := by rwa [ordered_row_twins]
  obtain ⟨exactR,twins⟩ := FiberCount.orderedTwins_eq_fifty (row B) size maxfive
    (show E.card ≤ 9 by omega) lower
  rw [ordered_row_twins] at exactR
  apply quarter_twin_frame_21 cap cov H (fun x hx => (mem_filter.mp (sub hx)).2) _ n size _ exactR.le
  · intro x hx
    obtain ⟨y,hy,ne,eq'⟩ := twins x hx
    exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,eq'.symm⟩
  · have := (one_double_bonus full cov one).1
    omega

/-- The only surviving one-double population requires at least three physical
points with the very same five-row. -/
theorem one_double_high_triple {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (ElevenCore.doubledTypes B).card = 1) :
    (low B).card = 20 ∧ ∃ x ∈ five B,
      3 ≤ ((five B).filter (fun y => row B y = row B x)).card := by
  have n := one_double_twenty full cov one
  refine ⟨n,?_⟩
  have cap (i : Block) := (full i).le
  have pop := (population cap cov).2
  obtain ⟨H,sub,size⟩ := exists_subset_card_eq (s := five B) (show 20 ≤ (five B).card by omega)
  by_contra! few
  let c := fun x : Point => ((H.erase x).filter (fun y => row B y = row B x)).card
  have lim (x : Point) (hx : x ∈ H) : c x ≤ 1 := by
    have sm := card_le_card (filter_subset_filter (fun y => row B y = row B x) sub)
    have f := few x (sub hx)
    have m : x ∈ FiberCount.fiber H (row B) x := by simp [FiberCount.fiber,hx]
    have sz := card_erase_add_one m
    rw [fiber_off_row] at sz
    change c x + 1 = (H.filter _).card at sz
    omega
  have upper := sum_le_sum lim
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,size] at upper
  have r := (one_double_populations full cov one).2 H sub (by omega)
  rw [n] at r
  norm_num at r
  have packed : 20 ≤ ∑ x ∈ H, c x := by simpa only [count_twins,c] using r
  have twins (x : Point) (hx : x ∈ H) : ∃ y ∈ H.erase x, row B x = row B y := by
    have positive : 0 < c x := by
      by_contra! zero
      have strict := sum_lt_sum lim ⟨x,hx,show c x < 1 by omega⟩
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,size] at strict
      omega
    obtain ⟨y,hy⟩ := card_pos.mp positive
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2.symm⟩
  apply quarter_twin_frame_20 cap cov H (fun x hx => (mem_filter.mp (sub hx)).2) twins n size
  · obtain ⟨q,div⟩ := one_double_bonus full cov one
    omega
  · simpa only [count_twins,c] using upper

#print axioms one_double_high_triple
#print axioms one_double_twenty
#print axioms one_double_forced_triple
#print axioms one_double_populations
#print axioms one_double_bonus
end CoverForty.Incidence
