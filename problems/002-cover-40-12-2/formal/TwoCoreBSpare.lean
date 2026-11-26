import SmallCorePrefix
import BranchPrice
import TripleLight

/-! In the second nonpencil geometry, two spare incidences force both hubs. -/
namespace CoverForty.TwoCoreB
open Finset Incidence SmallCore BranchPrice

def markedRows : Fin 5 → Mask := fun j => maskRow (![195,269,534,1066,2097] j)
def spare : Finset Block := {12,13,14}
def heavyRows : Finset Mask := {maskRow 12291,maskRow 20483,maskRow 24579}
def heavyLows (B : Blocks) : Finset Point :=
  (low B).filter (fun x => 2 ≤ (row B x ∩ spare).card)

private theorem heavy_catalogue (T : Mask) (rank : T.card = 4)
    (hits : ∀ j, (markedRows j ∩ T).Nonempty) (heavy : 2 ≤ (T ∩ spare).card) :
    T ∈ heavyRows := by
  classical
  let U := T \ spare
  have noSpare : ∀ j, Disjoint (markedRows j) spare := by decide +kernel
  have hitU (j : Fin 5) : (markedRows j ∩ U).Nonempty := by
    obtain ⟨i,hi⟩ := hits j
    obtain ⟨ha,ht⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨ht,fun hs => disjoint_left.mp (noSpare j) ha hs⟩⟩⟩
  have partition := card_sdiff_add_card_inter T spare
  have u2 : U.card ≤ 2 := by change U.card + _ = _ at partition; omega
  obtain ⟨a,ha⟩ := hitU 0
  have au := (mem_inter.mp ha).2
  have pairs : ∀ a b : Block, (∀ j, (markedRows j ∩ {a,b}).Nonempty) →
      a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide +kernel
  have atleast : ∃ b ∈ U, b ≠ a := by
    by_contra! absent
    have only : U ⊆ ({a,a} : Finset Block) := fun b hb => mem_insert.mpr (Or.inl (absent b hb))
    have imp := pairs a a (fun j => (hitU j).mono (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,only (mem_inter.mp hi).2⟩))
    rcases imp with h | h
    · exact (by decide : (0 : Block) ≠ 1) (h.1.symm.trans h.2)
    · exact (by decide : (0 : Block) ≠ 1) (h.2.symm.trans h.1)
  obtain ⟨b,bu,ba⟩ := atleast
  have eqU : ({a,b} : Finset Block) = U :=
    eq_of_subset_of_card_le (insert_subset au (singleton_subset_iff.mpr bu)) (by rw [card_pair ba.symm]; exact u2)
  have hub : U = ({0,1} : Finset Block) := by
    have h := pairs a b (fun j => eqU.symm ▸ hitU j)
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eqU.symm
    · exact eqU.symm.trans (by decide +kernel)
  have n : (T ∩ spare).card = 2 := by
    have uc : U.card = 2 := hub ▸ (by decide : ({0,1} : Finset Block).card = 2)
    change U.card + _ = _ at partition
    omega
  obtain ⟨c,d,ne,eqSp⟩ := card_eq_two.mp n
  have cS : c ∈ spare := (mem_inter.mp (eqSp.symm ▸ mem_insert_self c _)).2
  have dS : d ∈ spare := (mem_inter.mp (eqSp.symm ▸ mem_insert_of_mem (mem_singleton_self d))).2
  have finite : ∀ c d : Block, c ∈ spare → d ∈ spare → c ≠ d →
      (({0,1} : Finset Block) ∪ {c,d}) ∈ heavyRows := by decide +kernel
  have eq : U ∪ (T ∩ spare) = T := sdiff_union_inter T spare
  rw [hub,eqSp] at eq
  exact eq ▸ finite c d cS dS ne
theorem heavy_row {B : Blocks} (cov : L14.CoversPairs B)
    (a : Fin 5 → Point) (ar : ∀ j, row B (a j) = markedRows j)
    {x : Point} (hx : x ∈ heavyLows B) : row B x ∈ heavyRows := by
  obtain ⟨lo,h⟩ := mem_filter.mp hx
  apply heavy_catalogue _ (mem_filter.mp lo).2 _ h
  intro j
  rw [← ar j]
  exact card_pos.mp (positive_hits cov (a j) x)

set_option maxRecDepth 25000 in
theorem heavy_rows_le_two {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (a : Fin 5 → Point) (ar : ∀ j, row B (a j) = markedRows j) :
    ((heavyLows B).image (row B)).card ≤ 2 := by
  let S := (heavyLows B).image (row B)
  have sub : S ⊆ heavyRows := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact heavy_row cov a ar hx
  by_contra! h
  change 2 < S.card at h
  have hc : heavyRows.card = 3 := by decide +kernel
  have eq : S = heavyRows := eq_of_subset_of_card_le sub (by omega)
  have match' : tripleMatching S := by
    simpa only [S,prefixRows,empty_val,Multiset.map_zero,Multiset.toFinset_zero,empty_union] using physical_matching full cov (P := ∅) (K := heavyLows B) (empty_subset _)
      (filter_subset _ _)
  rw [eq] at match'
  have eqRows := match' (maskRow 12291) (by decide +kernel) (maskRow 20483)
    (by decide +kernel) (maskRow 24579) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : maskRow 20483 ≠ maskRow 24579) eqRows

theorem heavy_lows_le_two {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (a : Fin 5 → Point) (ar : ∀ j, row B (a j) = markedRows j)
    (single : Set.InjOn (row B) (heavyLows B : Set Point)) : (heavyLows B).card ≤ 2 := by
  rw [← card_image_of_injOn single]
  exact heavy_rows_le_two full cov a ar

private theorem heavy_pair_geometry :
    ∀ U ∈ heavyRows, ∀ V ∈ heavyRows, U ≠ V →
      ∃ a ∈ spare, ∃ b ∈ spare, a ≠ b ∧
        (U ∩ V).card = 3 ∧ U = insert a (U ∩ V) ∧ V = insert b (U ∩ V) := by
  decide +kernel

/-- A second heavy low type forces a common group of eight high points using two
spares. Both spare columns then have at most four low occupants. -/
theorem heavy_pair_spare_pressure {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (p : Fin 5 → Point) (pr : ∀ j, row B (p j) = markedRows j)
    {x y : Point} (hx : x ∈ heavyLows B) (hy : y ∈ heavyLows B)
    (ne : row B x ≠ row B y) :
    ∃ a ∈ spare, ∃ b ∈ spare, a ≠ b ∧ 8 ≤ (B a ∩ B b).card ∧
      Disjoint (low B) (B a ∩ B b) ∧ (low B ∩ B a).card ≤ 4 ∧ (low B ∩ B b).card ≤ 4 := by
  obtain ⟨a,ha,b,hb,diff,three,rx,ry⟩ :=
    heavy_pair_geometry _ (heavy_row cov p pr hx) _ (heavy_row cov p pr hy) ne
  have xy : x ≠ y := fun e => ne (congrArg (row B) e)
  have pc : ({x,y} : Finset Point).card = 2 := card_pair xy
  have piv : ∀ i ∈ row B x ∩ row B y, ({x,y} : Finset Point) ⊆ B i := by
    intro i hi z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_filter.mp (mem_inter.mp hi).1).2
    · obtain rfl := mem_singleton.mp hz
      exact (mem_filter.mp (mem_inter.mp hi).2).2
  have common := triple_common_lower (fun i => (full i).le) cov rx ry three piv
  obtain ⟨dis,l,r⟩ := triple_light_column (fun i => (full i).le) cov diff rx ry three piv pc.ge
  exact ⟨a,ha,b,hb,diff,by omega,dis,by omega,by omega⟩

#print axioms heavy_lows_le_two
#print axioms heavy_pair_spare_pressure


private def spareOrders : Fin 6 → Block × Block × Block :=
  ![(12,13,14),(12,14,13),(13,12,14),(13,14,12),(14,12,13),(14,13,12)]

set_option maxRecDepth 25000 in
private theorem heavy_pair_exact (X Y : Mask) (hx : X ∈ heavyRows) (hy : Y ∈ heavyRows) (ne : X ≠ Y) :
    ∃ a ∈ spare, ∃ b ∈ spare, ∃ c ∈ spare, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      X = ({0,1,a,c} : Finset Block) ∧ Y = ({0,1,b,c} : Finset Block) := by
  have h : ∃ k : Fin 6, let (a,b,c) := spareOrders k
      X = ({0,1,a,c} : Finset Block) ∧ Y = ({0,1,b,c} : Finset Block) := by
    simp only [heavyRows,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact ⟨3,by decide +kernel⟩
    · exact ⟨1,by decide +kernel⟩
    · exact ⟨5,by decide +kernel⟩
    · exact (ne rfl).elim
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨4,by decide +kernel⟩
    · exact ⟨2,by decide +kernel⟩
    · exact (ne rfl).elim
  have bits : ∀ k : Fin 6, let (a,b,c) := spareOrders k
      a ∈ spare ∧ b ∈ spare ∧ c ∈ spare ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide +kernel
  obtain ⟨k,eq⟩ := h
  have props := bits k
  rcases order : spareOrders k with ⟨a,b,c⟩
  rw [order] at eq props
  exact ⟨a,props.1,b,props.2.1,c,props.2.2.1,props.2.2.2.1,
    props.2.2.2.2.1,props.2.2.2.2.2,eq⟩
set_option maxRecDepth 25000 in
/-- With the common hub type doubled, all but at most one point in the dense
spare pair avoid both hubs and the third spare. -/
theorem heavy_pair_seven_off_hubs {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (p : Fin 5 → Point) (pr : ∀ j, row B (p j) = markedRows j)
    (double : markedRows 0 ∈ ElevenCore.doubledTypes B)
    {x y : Point} (hx : x ∈ heavyLows B) (hy : y ∈ heavyLows B)
    (ne : row B x ≠ row B y) :
    ∃ a ∈ spare, ∃ b ∈ spare, ∃ c ∈ spare, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      7 ≤ (((B a ∩ B b) \ (B 0 ∪ B 1 ∪ B c))).card := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,rx,ry⟩ :=
    heavy_pair_exact _ _ (heavy_row cov p pr hx) (heavy_row cov p pr hy) ne
  let S : Finset Block := {0,1,c}
  have c0 : c ≠ 0 := fun h => (by decide +kernel : (0 : Block) ∉ spare) (h ▸ hc)
  have c1 : c ≠ 1 := fun h => (by decide +kernel : (1 : Block) ∉ spare) (h ▸ hc)
  have sx : insert a S = row B x := by rw [rx]; ext i; simp [S]; tauto
  have sy : insert b S = row B y := by rw [ry]; ext i; simp [S]; tauto
  have three : S.card = 3 := by simp [S,card_insert_of_notMem,c0.symm,c1.symm]
  have xy : x ≠ y := fun e => ne (congrArg (row B) e)
  have pc : ({x,y} : Finset Point).card = 2 := card_pair xy
  have piv : ∀ i ∈ S, ({x,y} : Finset Point) ⊆ B i := by
    intro i hi z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_filter.mp (sx ▸ mem_insert_of_mem hi : i ∈ row B z)).2
    · obtain rfl := mem_singleton.mp hz
      exact (mem_filter.mp (sy ▸ mem_insert_of_mem hi : i ∈ row B z)).2
  let V := B a ∩ B b
  let W := B 0 ∪ B 1 ∪ B c
  let Bad := V ∩ W
  have common : 8 ≤ V.card := by
    have h := triple_common_lower (fun i => (full i).le) cov sx.symm sy.symm three piv
    change 8 ≤ (B a ∩ B b).card
    omega
  have noLow := (triple_light_column (fun i => (full i).le) cov ab sx.symm sy.symm three piv pc.ge).1
  have bad_cost (z : Point) (hz : z ∈ Bad) : 1 ≤ excess B x z := by
    obtain ⟨inV,inW⟩ := mem_inter.mp hz
    have ar : a ∈ row B x := sx ▸ mem_insert_self _ _
    have az : a ∈ row B z := mem_filter.mpr ⟨mem_univ _,(mem_inter.mp inV).1⟩
    have witness : ∃ i ∈ S, z ∈ B i := by
      rcases mem_union.mp inW with hub | third
      · rcases mem_union.mp hub with h0 | h1
        · exact ⟨0,by simp [S],h0⟩
        · exact ⟨1,by simp [S],h1⟩
      · exact ⟨c,by simp [S],third⟩
    obtain ⟨i,is,iz⟩ := witness
    have a0 : a ≠ 0 := fun e => (by decide +kernel : (0 : Block) ∉ spare) (e ▸ ha)
    have a1 : a ≠ 1 := fun e => (by decide +kernel : (1 : Block) ∉ spare) (e ▸ ha)
    have ai : a ≠ i := fun e => by
      have aS : a ∈ S := e.symm ▸ is
      simp [S,a0,a1,ac] at aS
    have ix : i ∈ row B x := sx ▸ mem_insert_of_mem is
    have sub : ({a,i} : Finset Block) ⊆ row B x ∩ row B z :=
      insert_subset (mem_inter.mpr ⟨ar,az⟩) (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨ix,mem_filter.mpr ⟨mem_univ _,iz⟩⟩))
    have h := card_le_card sub
    rw [card_pair ai] at h
    change 2 ≤ hits B x z at h
    unfold excess
    omega
  obtain ⟨rk,u,v,uv,ru,rv⟩ := ElevenCore.mem_doubledTypes.mp double
  have ul : u ∈ low B := mem_filter.mpr ⟨mem_univ _,by change (row B u).card = 4; rw [ru,rk]⟩
  have vl : v ∈ low B := mem_filter.mpr ⟨mem_univ _,by change (row B v).card = 4; rw [rv,rk]⟩
  have xl := (mem_filter.mp hx).1
  have yl := (mem_filter.mp hy).1
  have unequal (z : Point) (rz : row B z = markedRows 0) {t : Point} (ht : t ∈ heavyLows B) :
      z ≠ t := fun e => by
    have h := heavy_row cov p pr ht
    rw [← e,rz] at h
    exact (by decide +kernel : markedRows 0 ∉ heavyRows) h
  have uy := unequal u ru hy
  have vy := unequal v rv hy
  have ux := unequal u ru hx
  have vx := unequal v rv hx
  have hmarks : (row B x ∩ markedRows 0).card = 2 := by
    have hxR := heavy_row cov p pr hx
    simp only [heavyRows,mem_insert,mem_singleton] at hxR
    rcases hxR with h | h | h <;> rw [h] <;> decide +kernel
  have hu : excess B x u = 1 := by simp [excess,hits,ru,hmarks]
  have hv : excess B x v = 1 := by simp [excess,hits,rv,hmarks]
  have hxy : excess B x y = 2 := by
    have hxR := heavy_row cov p pr hx
    have hyR := heavy_row cov p pr hy
    simp only [heavyRows,mem_insert,mem_singleton] at hxR hyR
    rcases hxR with h | h | h <;> rcases hyR with k | k | k <;> rw [h,k] at ne
    all_goals first | exact (ne rfl).elim | rw [excess,hits,h,k]; decide +kernel
  let A : Finset Point := {u,v,y}
  have acount : ∑ z ∈ A, excess B x z = 4 := by simp [A,uv,uy,vy,hu,hv,hxy]
  have sep : Disjoint A Bad := by
    apply disjoint_left.mpr
    intro z hz hbad
    apply disjoint_left.mp noLow _ (mem_inter.mp hbad).1
    simp only [A,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ul
    · exact vl
    · exact yl
  have sub : A ∪ Bad ⊆ (univ : Finset Point).erase x := by
    intro z hz
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro eq
    subst z
    rcases mem_union.mp hz with hA | hBad
    · simp only [A,mem_insert,mem_singleton] at hA
      rcases hA with h | h | h
      · exact ux h.symm
      · exact vx h.symm
      · exact xy h
    · exact disjoint_left.mp noLow xl (mem_inter.mp hBad).1
  have total := sum_le_sum_of_subset (f := excess B x) sub
  rw [sum_union sep,acount] at total
  have budget := row_budget (fun i => (full i).le) cov x
  rw [(mem_filter.mp xl).2] at budget
  have weight := sum_le_sum (s := Bad) bad_cost
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at weight
  have parts := card_sdiff_add_card_inter V W
  change (V \ W).card + Bad.card = V.card at parts
  refine ⟨a,ha,b,hb,c,hc,ab,ac,bc,?_⟩
  change 7 ≤ (V \ W).card
  omega

#print axioms heavy_pair_seven_off_hubs


/-- A rank-five row in the dense spare pair, avoiding the two hubs and the
third spare, uses one hub leaf and one of the two crossing diagonals. -/
theorem off_hub_spare_pair_five {B : Blocks} (cov : L14.CoversPairs B)
    (p : Fin 5 → Point) (pr : ∀ j, row B (p j) = markedRows j)
    {a b c : Block} (ha : a ∈ spare) (hb : b ∈ spare)
    (ab : a ≠ b)
    {z : Point} (rank : (row B z).card = 5)
    (pair : z ∈ (B a ∩ B b) \ (B 0 ∪ B 1 ∪ B c)) :
    ∃ d ∈ ({6,7} : Finset Block), ∃ D ∈ ({({2,5} : Finset Block),{3,4}} : Finset Mask),
      row B z = insert a (insert b (insert d D)) := by
  let T := row B z
  obtain ⟨base,out⟩ := mem_sdiff.mp pair
  have az : a ∈ T := mem_filter.mpr ⟨mem_univ _,(mem_inter.mp base).1⟩
  have bz : b ∈ T := mem_filter.mpr ⟨mem_univ _,(mem_inter.mp base).2⟩
  have hz0 : (0 : Block) ∉ T := fun h => out (mem_union_left _ (mem_union_left _ (mem_filter.mp h).2))
  have hz1 : (1 : Block) ∉ T := fun h => out (mem_union_left _ (mem_union_right _ (mem_filter.mp h).2))
  have hits (j : Fin 5) : (markedRows j ∩ T).Nonempty := by
    rw [← pr j]
    exact card_pos.mp (positive_hits cov (p j) z)
  obtain ⟨d,hd⟩ := hits 0
  have dT := (mem_inter.mp hd).2
  have leaf : d ∈ ({6,7} : Finset Block) := by
    have S : markedRows 0 = ({0,1,6,7} : Finset Block) := by decide +kernel
    have dm := (mem_inter.mp hd).1
    rw [S] at dm
    rcases mem_insert.mp dm with h | rest
    · exact (hz0 (h ▸ dT)).elim
    · rcases mem_insert.mp rest with h | rest
      · exact (hz1 (h ▸ dT)).elim
      · exact rest
  have notSpare : ∀ d ∈ ({6,7} : Finset Block), d ∉ spare := by decide +kernel
  have da : d ≠ a := fun e => notSpare d leaf (e.symm ▸ ha)
  have db : d ≠ b := fun e => notSpare d leaf (e.symm ▸ hb)
  let removed : Finset Block := {a,b,d}
  have three : removed.card = 3 := by simp [removed,card_insert_of_notMem,ab,da.symm,db.symm]
  have sub : removed ⊆ T := insert_subset az (insert_subset bz (singleton_subset_iff.mpr dT))
  let U := T \ removed
  have n : U.card = 2 := by
    change (T \ removed).card = 2
    rw [card_sdiff_of_subset sub,rank,three]
  obtain ⟨s,t,_,eq⟩ := card_eq_two.mp n
  have hU (j : Fin 5) (j0 : j ≠ 0) : (markedRows j ∩ U).Nonempty := by
    obtain ⟨q,hq⟩ := hits j
    obtain ⟨mark,tq⟩ := mem_inter.mp hq
    have ns : Disjoint (markedRows j) spare := (by decide +kernel : ∀ i, Disjoint (markedRows i) spare) j
    have nd : d ∉ markedRows j :=
      (by decide +kernel : ∀ (i : Fin 5) (u : Block), i ≠ 0 → u ∈ ({6,7} : Finset Block) →
        u ∉ markedRows i) j d j0 leaf
    have qout : q ∉ removed := by
      intro h
      simp only [removed,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact disjoint_left.mp ns mark ha
      · exact disjoint_left.mp ns mark hb
      · exact nd mark
    exact ⟨q,mem_inter.mpr ⟨mark,mem_sdiff.mpr ⟨tq,qout⟩⟩⟩
  have sT : s ∈ T := (mem_sdiff.mp (eq.symm ▸ mem_insert_self s _ : s ∈ U)).1
  have tT : t ∈ T := (mem_sdiff.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self t) : t ∈ U)).1
  have check : ∀ s t : Block, s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 →
      (∀ j : Fin 5, j ≠ 0 → (markedRows j ∩ ({s,t} : Finset Block)).Nonempty) →
      ({s,t} : Finset Block) ∈ ({({2,5} : Finset Block),{3,4}} : Finset Mask) := by decide +kernel
  have diagonal := check s t (fun e => hz0 (e ▸ sT)) (fun e => hz1 (e ▸ sT))
    (fun e => hz0 (e ▸ tT)) (fun e => hz1 (e ▸ tT)) (fun j j0 => eq ▸ hU j j0)
  refine ⟨d,leaf,{s,t},diagonal,?_⟩
  have partition : U ∪ removed = T := sdiff_union_of_subset sub
  rw [eq] at partition
  change T = _
  rw [← partition]
  ext i
  simp [removed]
  tauto

#print axioms off_hub_spare_pair_five
end CoverForty.TwoCoreB
