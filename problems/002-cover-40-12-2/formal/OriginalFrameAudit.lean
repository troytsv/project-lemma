import LowTrade
import IncidenceBounds
import TripleLight
import ForkPressure

namespace CoverForty.Incidence
open Finset LowTrade ElevenCore

/-- An exchange along a balanced orientation leaves the column loads unchanged.
The common three-subset of each exchanged row contributes equally on both sides. -/
theorem balanced_triple_exchange {B : Blocks} {P : Finset Point} {f : Point → Point}
    (tails heads : Point → Block) (cores : Point → Finset Block)
    (source : ∀ x ∈ P, row B x = insert (tails x) (cores x))
    (target : ∀ x ∈ P, row B (f x) = insert (heads x) (cores x))
    (tailFresh : ∀ x ∈ P, tails x ∉ cores x)
    (headFresh : ∀ x ∈ P, heads x ∉ cores x)
    (flow : ∀ i, (P.filter (fun x => tails x = i)).card =
      (P.filter (fun x => heads x = i)).card) :
    balanced B P f := by
  intro i
  have splitRow (a : Block) (S : Finset Block) (h : a ∉ S) :
      (if i ∈ insert a S then 1 else 0 : ℕ) =
        (if a = i then 1 else 0) + (if i ∈ S then 1 else 0) := by
    by_cases e : a = i
    · subst i
      simp [h]
    · simp [e, Ne.symm e]
  have split (as : Point → Block) (g : Point → Point)
      (h : ∀ x ∈ P, row B (g x) = insert (as x) (cores x))
      (fresh : ∀ x ∈ P, as x ∉ cores x) :
      (P.filter (fun x => g x ∈ B i)).card =
        (P.filter (fun x => as x = i)).card + (P.filter (fun x => i ∈ cores x)).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hit : g x ∈ B i ↔ i ∈ row B (g x) := by simp [row]
    simpa only [← h x hx, ← hit] using splitRow _ _ (fresh x hx)
  rw [split heads f target headFresh]
  have left := split tails id source tailFresh
  rw [flow] at left
  rw [inter_comm]
  exact left.symm

/-- Any nonempty balanced orientation of disjoint singleton partner exchanges
is impossible in a full cover chosen to be trade-free. -/
theorem no_balanced_triple_exchange {B : Blocks} {P : Finset Point} {f : Point → Point}
    (noTrade : ∀ (P : Finset Point) (f : Point → Point), balanced B P f →
      (∀ x ∈ P, ∀ y, row B y = row B x → y = x) → (∀ x ∈ P, f x ∉ P) →
      (∀ x ∈ P, rank B (f x) = 4) → (∀ x ∈ P, row B (f x) ∉ doubledTypes B) →
      Set.InjOn (fun x => row B (f x)) P → P = ∅)
    (tails heads : Point → Block) (cores : Point → Finset Block)
    (source : ∀ x ∈ P, row B x = insert (tails x) (cores x))
    (target : ∀ x ∈ P, row B (f x) = insert (heads x) (cores x))
    (tailFresh : ∀ x ∈ P, tails x ∉ cores x)
    (headFresh : ∀ x ∈ P, heads x ∉ cores x)
    (flow : ∀ i, (P.filter (fun x => tails x = i)).card =
      (P.filter (fun x => heads x = i)).card)
    (donors : ∀ x ∈ P, ∀ y, row B y = row B x → y = x)
    (disjoint : ∀ x ∈ P, f x ∉ P) (four : ∀ x ∈ P, rank B (f x) = 4)
    (fresh : ∀ x ∈ P, row B (f x) ∉ doubledTypes B)
    (distinct : Set.InjOn (fun x => row B (f x)) P) : P = ∅ :=
  noTrade P f (balanced_triple_exchange tails heads cores source target tailFresh headFresh flow)
    donors disjoint four fresh distinct

/-- On a triple edge involving a doubled type, the differing block on the
doubled side contains exactly the two physical copies among its low points. -/
theorem doubled_differing_column_exclusive {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x twin y : Point} (lx : x ∈ low B)
    (distinct : x ≠ twin) (same : row B twin = row B x)
    {S : Finset Block} {a b : Block} (ab : a ≠ b)
    (rx : row B x = insert a S) (ry : row B y = insert b S)
    (aFresh : a ∉ S) (three : S.card = 3) :
    low B ∩ B a = {x,twin} := by
  have xy : x ≠ y := by
    intro eq
    have m : a ∈ row B y := eq ▸ (rx.symm ▸ mem_insert_self a S)
    rw [ry] at m
    exact (mem_insert.mp m).elim ab aFresh
  have ty : twin ≠ y := by
    intro eq
    have m : a ∈ row B y := eq ▸ (same.trans rx).symm ▸ mem_insert_self a S
    rw [ry] at m
    exact (mem_insert.mp m).elim ab aFresh
  have lt : twin ∈ low B := by
    have r : rank B twin = 4 := by
      change (row B twin).card = 4
      rw [same]
      exact (mem_filter.mp lx).2
    exact mem_filter.mpr ⟨mem_univ _,r⟩
  let P : Finset Point := {x,twin,y}
  have pcard : P.card = 3 := by
    have out : x ∉ ({twin,y} : Finset Point) := by simp [distinct,xy]
    rw [show P = insert x {twin,y} from rfl, card_insert_of_notMem out, card_pair ty]
  have psub : ∀ i ∈ S, P ⊆ B i := by
    intro i hi k hk
    have map (w : Point) (c : Block) (r : row B w = insert c S) : w ∈ B i := by
      have m : i ∈ row B w := r.symm ▸ mem_insert_of_mem hi
      simpa only [row,mem_filter,mem_univ,true_and] using m
    simp only [P, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact map k a rx
    · exact map k a (same.trans rx)
    · exact map k b ry
  have bound := (triple_light_column cap cov ab rx ry three psub (by omega)).2.1
  rw [pcard] at bound
  have left : ({x,twin} : Finset Point) ⊆ low B ∩ B a := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · have m : a ∈ row B k := rx.symm ▸ mem_insert_self a S
      exact mem_inter.mpr ⟨lx,by simpa only [row,mem_filter,mem_univ,true_and] using m⟩
    · have m : a ∈ row B k := (same.trans rx).symm ▸ mem_insert_self a S
      exact mem_inter.mpr ⟨lt,by simpa only [row,mem_filter,mem_univ,true_and] using m⟩
  apply (eq_of_subset_of_card_le left _).symm
  rw [card_pair distinct]
  omega

def triplePartners (B : Blocks) (x : Point) : Finset Point :=
  ((low B).erase x).filter (fun y => hits B x y = 3)

def equalPartners (B : Blocks) (x : Point) : Finset Point :=
  ((low B).erase x).filter (fun y => row B x = row B y)

/-- Ordered bonus is twice the ordered triple count plus six times the ordered
duplicate count. All counts distinguish physical copies. -/
theorem totalBonus_partners {B : Blocks} (cov : L14.CoversPairs B) :
    totalBonus B = 2 * (∑ x ∈ low B, (triplePartners B x).card) +
      6 * (∑ x ∈ low B, (equalPartners B x).card) := by
  unfold totalBonus
  have each (x : Point) (hx : x ∈ low B) :
      ∑ y ∈ (low B).erase x, bonus B x y =
      (triplePartners B x).card * 2 + (equalPartners B x).card * 6 := by
    have term (y : Point) (hy : y ∈ (low B).erase x) :
        bonus B x y = (if hits B x y = 3 then 2 else 0) +
          (if row B x = row B y then 6 else 0) := by
      have rx := (mem_filter.mp hx).2
      have ry := (mem_filter.mp (mem_of_mem_erase hy)).2
      have pos := positive_hits cov x y
      have a : excess B x y = 2 ↔ hits B x y = 3 := by unfold excess; omega
      have b : excess B x y = 3 ↔ hits B x y = 4 := by unfold excess; omega
      simp only [bonus, a, b, hits_eq_iff_rows_eq rx ry]
    rw [sum_congr rfl term, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp [triplePartners, equalPartners, Nat.mul_comm]
  rw [sum_congr rfl each, sum_add_distrib, ← sum_mul, ← sum_mul, mul_comm 2, mul_comm 6]

/-- At most one doubled type contributes at most two ordered equal partners. -/
theorem equalPartners_sum_le_two {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (one : (doubledTypes B).card ≤ 1) :
    (∑ x ∈ low B, (equalPartners B x).card) ≤ 2 := by
  let D := (low B).filter (fun x => row B x ∈ doubledTypes B)
  have size : D.card ≤ 2 := by
    by_cases nonempty : D.Nonempty
    · obtain ⟨p, hp⟩ := nonempty
      have plow := (mem_filter.mp hp).1
      have rowD := (mem_filter.mp hp).2
      have sub : D ⊆ univ.filter (fun y => row B y = row B p) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, card_le_one.mp one _ (mem_filter.mp hx).2 _ rowD⟩
      exact (card_le_card sub).trans (multiplicity_le_two cap cov p (mem_filter.mp plow).2)
    · rw [not_nonempty_iff_eq_empty.mp nonempty, card_empty]
      decide
  have term (x : Point) (hx : x ∈ low B) :
      (equalPartners B x).card ≤ if x ∈ D then 1 else 0 := by
    let E := univ.filter (fun y => row B y = row B x)
    have self : x ∈ E := by simp [E]
    have erase : equalPartners B x ⊆ E.erase x := by
      intro y hy
      obtain ⟨yLow, yeq⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp yLow).1, mem_filter.mpr ⟨mem_univ _, yeq.symm⟩⟩
    have lower := card_le_card erase
    have upper := multiplicity_le_two cap cov x (mem_filter.mp hx).2
    rw [card_erase_of_mem self] at lower
    split_ifs with inD
    · change E.card ≤ 2 at upper
      omega
    · by_contra! h
      obtain ⟨y, hy⟩ := card_pos.mp h
      obtain ⟨yLow, same⟩ := mem_filter.mp hy
      have rowD := mem_doubledTypes.mpr
        ⟨(mem_filter.mp hx).2, x, y, (mem_erase.mp yLow).1.symm, rfl, same.symm⟩
      exact inD (mem_filter.mpr ⟨hx,rowD⟩)
  have h := sum_le_sum (s := low B) term
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  have eq : (low B).filter (fun x => x ∈ D) = D := by
    ext x
    exact mem_filter.trans ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  rw [eq] at h
  exact h.trans (by simpa using size)

def representativeTriples (B : Blocks) (S : Finset Point) : Finset (Point × Point) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ hits B p.1 p.2 = 3)

def differingSupport (B : Blocks) (pair : Point × Point) : Finset Block :=
  ((row B pair.1) \ (row B pair.2)) ∪ ((row B pair.2) \ (row B pair.1))

theorem triple_rows_split {B : Blocks} {x y : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (hit : hits B x y = 3) :
    ∃ a b : Block, a ≠ b ∧
      a ∉ row B x ∩ row B y ∧ b ∉ row B x ∩ row B y ∧
      row B x = insert a (row B x ∩ row B y) ∧
      row B y = insert b (row B x ∩ row B y) ∧
      differingSupport B (x,y) = {a,b} := by
  let X := row B x
  let Y := row B y
  have cx : X.card = 4 := rx
  have cy : Y.card = 4 := ry
  have h : (X ∩ Y).card = 3 := hit
  have lx := card_sdiff_add_card_inter X Y
  have ly := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at ly
  obtain ⟨a,ea⟩ := card_eq_one.mp (show (X \ Y).card = 1 by omega)
  obtain ⟨b,eb⟩ := card_eq_one.mp (show (Y \ X).card = 1 by omega)
  have am := mem_sdiff.mp (ea ▸ mem_singleton_self a : a ∈ X \ Y)
  have bm := mem_sdiff.mp (eb ▸ mem_singleton_self b : b ∈ Y \ X)
  refine ⟨a,b,fun e => am.2 (e ▸ bm.1),fun e => am.2 (mem_inter.mp e).2,
    fun e => bm.2 (mem_inter.mp e).1, ?_, ?_, ?_⟩
  · change X = insert a (X ∩ Y)
    have eq : X \ Y ∪ X ∩ Y = X := sdiff_union_inter X Y
    simpa only [ea,singleton_union] using eq.symm
  · change Y = insert b (X ∩ Y)
    have eq : Y \ X ∪ Y ∩ X = Y := sdiff_union_inter Y X
    simpa only [eb,singleton_union,inter_comm Y X] using eq.symm
  · change (X \ Y) ∪ (Y \ X) = _
    rw [ea,eb,singleton_union]

/-- The representative triple pairs form a matching on the physical representatives. -/
theorem representativeTriples_disjoint {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (inj : Set.InjOn (row B) (S : Set Point))
    {p q : Point × Point} (hp : p ∈ representativeTriples B S)
    (hq : q ∈ representativeTriples B S) (ne : p ≠ q) :
    Disjoint ({p.1,p.2} : Finset Point) {q.1,q.2} := by
  obtain ⟨pp,pOrder,pHit⟩ := mem_filter.mp hp
  obtain ⟨qp,qOrder,qHit⟩ := mem_filter.mp hq
  obtain ⟨ps,ts⟩ := mem_product.mp pp
  obtain ⟨qs,us⟩ := mem_product.mp qp
  have rk (x : Point) (hx : x ∈ S) : rank B x = 4 := (mem_filter.mp (lo hx)).2
  have partner {x y z : Point} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : hits B x y = 3) (xz : hits B x z = 3) : y = z :=
    inj hy hz (triple_partners_equal full cov (rk x hx) (rk y hy) (rk z hz) xy xz)
  have flip (x y : Point) (h : hits B x y = 3) : hits B y x = 3 := by
    simpa [hits,inter_comm] using h
  apply disjoint_left.mpr
  intro x xp xq
  simp only [mem_insert,mem_singleton] at xp xq
  rcases xp with xp | xp <;> rcases xq with xq | xq
  · have first := xp.symm.trans xq
    have second := partner ps ts us pHit (first ▸ qHit)
    exact ne (Prod.ext first second)
  · have swap := xp.symm.trans xq
    have other := partner ps ts qs pHit (swap ▸ flip q.1 q.2 qHit)
    exact (not_lt_of_ge (by simpa only [swap,other] using qOrder.le)) pOrder
  · have swap := xp.symm.trans xq
    have other := partner ts ps us (flip p.1 p.2 pHit) (swap ▸ qHit)
    exact (not_lt_of_ge (by simpa only [swap,other] using qOrder.le)) pOrder
  · have second := xp.symm.trans xq
    have first := partner ts ps qs (flip p.1 p.2 pHit) (second ▸ flip q.1 q.2 qHit)
    exact ne (Prod.ext first second)

private def tripleCount (B : Blocks) (S : Finset Point) : ℕ :=
  ∑ x ∈ S, ((S.erase x).filter (fun y => hits B x y = 3)).card

private theorem count_triples {B : Blocks} {S : Finset Point} (lo : S ⊆ low B) :
    tripleCount B S = 2 * (representativeTriples B S).card := by
  have noSelf (x : Point) (hx : x ∈ S) : hits B x x ≠ 3 := by
    rw [show hits B x x = rank B x by simp [hits,rank], (mem_filter.mp (lo hx)).2]
    decide
  have erased (x : Point) (hx : x ∈ S) :
      (S.erase x).filter (fun y => hits B x y = 3) = S.filter (fun y => hits B x y = 3) := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => noSelf x hx (e ▸ h.2),h.1⟩,h.2⟩⟩
  let tally (x y : Point) : ℕ := if x < y ∧ hits B x y = 3 then 1 else 0
  have part (x : Point) (hx : x ∈ S) (y : Point) : (if hits B x y = 3 then 1 else 0 : ℕ) =
      tally x y + tally y x := by
    have flip : hits B y x = hits B x y := by simp [hits,inter_comm]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [tally,h,not_lt_of_gt h,flip]
    · simp [tally,noSelf x hx]
    · simp [tally,h,not_lt_of_gt h,flip]
  unfold tripleCount representativeTriples
  rw [sum_congr rfl (fun x hx => congrArg Finset.card (erased x hx))]
  have count : ((S ×ˢ S).filter (fun p : Point × Point => p.1 < p.2 ∧ hits B p.1 p.2 = 3)).card =
      ∑ x ∈ S, ∑ y ∈ S, tally x y := by
    rw [card_filter, sum_product]
  rw [count]
  simp only [card_filter]
  have split : (∑ x ∈ S, ∑ y ∈ S, (if hits B x y = 3 then 1 else 0 : ℕ)) =
      (∑ x ∈ S, ∑ y ∈ S, tally x y) + (∑ x ∈ S, ∑ y ∈ S, tally y x) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun y _ => part x hx y)
  rw [split]
  have flip : (∑ x ∈ S, ∑ y ∈ S, tally y x) = ∑ x ∈ S, ∑ y ∈ S, tally x y := sum_comm
  rw [flip]
  omega

theorem physical_triples_twice (B : Blocks) :
    (∑ x ∈ low B, (triplePartners B x).card) = 2*(representativeTriples B (low B)).card :=
  count_triples Subset.rfl

private theorem tripleCount_insert {B : Blocks} {S : Finset Point} {p : Point} (out : p ∉ S) :
    tripleCount B (insert p S) = tripleCount B S + 2*(S.filter (fun x => hits B p x = 3)).card := by
  have inside (x : Point) (hx : x ∈ S) :
      (((insert p S).erase x).filter (fun y => hits B x y = 3)).card =
      (if hits B p x = 3 then 1 else 0) + ((S.erase x).filter (fun y => hits B x y = 3)).card := by
    have ne : x ≠ p := fun eq => out (eq ▸ hx)
    rw [erase_insert_of_ne ne.symm, card_filter, sum_insert (fun h => out (mem_of_mem_erase h))]
    rw [card_filter]
    simp only [hits,inter_comm (row B x) (row B p)]
    rfl
  unfold tripleCount
  rw [sum_insert out, erase_insert out, sum_congr rfl inside, sum_add_distrib, ← card_filter]
  omega

/-- One extra copy can add at most two ordered triple incidences. -/
theorem ordered_triples_le_representatives {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (inj : Set.InjOn (row B) S) (few : ((low B) \ S).card ≤ 1) :
    (∑ x ∈ low B, (triplePartners B x).card) ≤ 2 * (representativeTriples B S).card + 2 := by
  change tripleCount B (low B) ≤ _
  by_cases z : low B \ S = ∅
  · have eq := sdiff_eq_empty_iff_subset.mp z
    rw [show low B = S from Subset.antisymm eq lo, count_triples lo]
    omega
  · have eq : ((low B) \ S).card = 1 := by
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
      omega
    obtain ⟨p, same⟩ := card_eq_one.mp eq
    have part := union_sdiff_of_subset lo
    rw [same, union_singleton] at part
    have out : p ∉ S := (mem_sdiff.mp (same ▸ mem_singleton_self p)).2
    have plow : p ∈ low B := (mem_sdiff.mp (same ▸ mem_singleton_self p)).1
    have max : (S.filter (fun x => hits B p x = 3)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xs,hitx⟩ := mem_filter.mp hx
      obtain ⟨ys,hity⟩ := mem_filter.mp hy
      exact inj xs ys (triple_partners_equal full cov (mem_filter.mp plow).2
        (mem_filter.mp (lo xs)).2 (mem_filter.mp (lo ys)).2 hitx hity)
    rw [← part, tripleCount_insert out, count_triples lo]
    omega

/-- At most one doubled type lets us keep every low row type and remove at
most one physical point. -/
theorem distinct_low_representatives {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (one : (doubledTypes B).card ≤ 1) :
    ∃ S : Finset Point, S ⊆ low B ∧ Set.InjOn (row B) (S : Set Point) ∧
      ((low B) \ S).card ≤ 1 ∧ ∀ x ∈ low B, ∃ y ∈ S, row B x = row B y := by
  by_cases no : (doubledTypes B).card = 0
  · refine ⟨low B, Subset.rfl, ?_, by simp, fun x hx => ⟨x,hx,rfl⟩⟩
    intro x hx y _ eq
    by_contra ne
    have d : row B x ∈ doubledTypes B :=
      mem_doubledTypes.mpr ⟨(mem_filter.mp hx).2,x,y,ne,rfl,eq.symm⟩
    have := card_pos.mpr ⟨_,d⟩
    omega
  have unique : (doubledTypes B).card = 1 := by omega
  obtain ⟨T,only⟩ := card_eq_one.mp unique
  obtain ⟨four,p,q,pq,pr,qr⟩ := mem_doubledTypes.mp
    (only ▸ mem_singleton_self T : T ∈ doubledTypes B)
  have rp : rank B p = 4 := by simpa [rank,pr] using four
  have rq : rank B q = 4 := by simpa [rank,qr] using four
  have pL : p ∈ low B := mem_filter.mpr ⟨mem_univ _,rp⟩
  have qL : q ∈ low B := mem_filter.mpr ⟨mem_univ _,rq⟩
  let S := (low B).erase p
  let F := univ.filter (fun y => row B y = row B p)
  have pm : p ∈ F := by simp [F]
  have bound : F.card ≤ 2 := multiplicity_le_two cap cov p rp
  have remaining : (F.erase p).card ≤ 1 := by rw [card_erase_of_mem pm]; omega
  refine ⟨S, erase_subset _ _, ?_, ?_, ?_⟩
  · intro x hx y hy same
    by_contra ne
    have r := (mem_filter.mp (mem_of_mem_erase hx)).2
    have rowD : row B x ∈ doubledTypes B := mem_doubledTypes.mpr ⟨r,x,y,ne,rfl,same.symm⟩
    rw [only,mem_singleton] at rowD
    have xf : x ∈ F.erase p := mem_erase.mpr
      ⟨(mem_erase.mp hx).1,by simp [F,rowD,pr]⟩
    have yf : y ∈ F.erase p := mem_erase.mpr
      ⟨(mem_erase.mp hy).1,by simp [F,← same,rowD,pr]⟩
    exact ne (card_le_one.mp remaining _ xf _ yf)
  · have eq : low B \ S = {p} := by
      ext x
      by_cases e : x = p
      · subst x
        simp [S,pL]
      · simp [S,e]
    rw [eq,card_singleton]
  · intro x hx
    by_cases eq : x = p
    · subst x
      exact ⟨q,mem_erase.mpr ⟨pq.symm,qL⟩,pr.trans qr.symm⟩
    · exact ⟨x,mem_erase.mpr ⟨eq,hx⟩,rfl⟩

theorem original_weight_exclusion_of_partner_counts {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (triples : (∑ x ∈ low B, (triplePartners B x).card) ≤ 12)
    (equals : (∑ x ∈ low B, (equalPartners B x).card) ≤ 2) : False := by
  have large := large_bonus cap cov
  rw [totalBonus_partners cov] at large
  omega

/-- With at most five distinct edge supports, the original 13/70 proof closes
provided each representative triple gives a different support. -/
theorem original_weight_exclusion_of_five_supports {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (one : (doubledTypes B).card ≤ 1) {S : Finset Point} (lo : S ⊆ low B)
    (rows : Set.InjOn (row B) (S : Set Point)) (few : ((low B) \ S).card ≤ 1)
    (distinct : Set.InjOn (differingSupport B) (representativeTriples B S : Set (Point × Point)))
    (edges : ((representativeTriples B S).image (differingSupport B)).card ≤ 5) : False := by
  have cap : ∀ i, (B i).card ≤ 12 := fun i => (full i).le
  have ordered := ordered_triples_le_representatives full cov lo rows few
  rw [card_image_of_injOn distinct] at edges
  exact original_weight_exclusion_of_partner_counts cap cov (by omega) (equalPartners_sum_le_two cap cov one)

#print axioms doubled_differing_column_exclusive
#print axioms balanced_triple_exchange
#print axioms no_balanced_triple_exchange
#print axioms equalPartners_sum_le_two
#print axioms representativeTriples_disjoint
#print axioms distinct_low_representatives
#print axioms ordered_triples_le_representatives
#print axioms original_weight_exclusion_of_partner_counts
#print axioms original_weight_exclusion_of_five_supports
end CoverForty.Incidence
