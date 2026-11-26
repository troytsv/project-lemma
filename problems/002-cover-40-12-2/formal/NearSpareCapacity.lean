import NearPencilCore

namespace CoverForty.PencilRows
open Finset Incidence

private theorem partition_block (i : Block) :
    i = 0 ∨ i ∈ petalBlocks ∨ i = 13 ∨ i = 14 := by
  fin_cases i <;> decide

private theorem partition_petal (i : Block) (h : i ∈ petalBlocks) :
    ∃ k a, i = petal k a := by
  obtain ⟨⟨k,a⟩,_,e⟩ := mem_image.mp h
  exact ⟨k,a,e.symm⟩

theorem singleton_center_mass {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    4 ≤ ∑ x ∈ nearCenters B s, (row B x ∩ petalSet 0).card := by
  let C := nearCenters B s
  let f (x : Point) (j : Fin 4) := (row B x ∩ petalSet j).card
  have split (x : Point) : ∑ j, f x j = petalDegree B x := by
    simp_rw [f, ← centerPetalPairs_ray_card]
    rw [sum_card_fiberwise_eq_card_filter]
    simpa using centerPetalPairs_degree B x
  obtain ⟨anch,ar⟩ := near_anchors r
  have lower : 10 ≤ ∑ x ∈ C, petalDegree B x := by
    have h := sum_le_sum (s := C) (fun x _ => every_point_two_petals (fun i => (full i).le) cov anch ar x)
    simpa [C, near_center_card full r] using h
  simp_rw [← split] at lower
  rw [sum_comm, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at lower
  have h1 := near_ray_room full cov r 1
  have h2 := near_ray_room full cov r 2
  have h3 := near_ray_room full cov r 3
  simp only [Fin.sum_univ_one] at lower
  change 10 ≤ (∑ x ∈ C, f x 0) + ((∑ x ∈ C, f x 1) + ((∑ x ∈ C, f x 2) + ∑ x ∈ C, f x 3)) at lower
  change (∑ x ∈ C, f x 1) ≤ 2 at h1
  change (∑ x ∈ C, f x 2) ≤ 2 at h2
  change (∑ x ∈ C, f x 3) ≤ 2 at h3
  change 4 ≤ ∑ x ∈ C, f x 0
  omega

private theorem exterior_cap_of_center_points {B : Blocks} (full : ∀ i, (B i).card = 12)
    (i : Block) {T : Finset Point} (inside : T ⊆ B 0) (col : T ⊆ B i) :
    (B i ∩ exterior B).card + T.card ≤ 12 := by
  have dis : Disjoint (B i ∩ exterior B) T := disjoint_left.mpr fun x hx ht =>
    (mem_sdiff.mp (mem_inter.mp hx).2).2 (inside ht)
  have h := card_le_card (union_subset (inter_subset_left : B i ∩ exterior B ⊆ B i) col)
  rwa [card_union_of_disjoint dis, full] at h

/-- A regular center which uses only one spare block can share that block with
at most two further centers. -/
theorem exclusive_spare_at_most_three {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s)
    {x : Point} (regular : x ∈ regularCenters B s) {i j : Block}
    (spares : (i = 13 ∧ j = 14) ∨ (i = 14 ∧ j = 13))
    (lacks : x ∉ B j) :
    (nearCenters B s ∩ B i).card ≤ 3 := by
  classical
  let C := nearCenters B s
  let W := low B \ B 0
  let E := exterior B
  have hx : x ∈ C := (mem_filter.mp regular).1
  have degree : petalDegree B x = 2 := (mem_filter.mp regular).2
  obtain ⟨p,q,pq,pair⟩ := card_eq_two.mp degree
  have hp : p ∈ row B x ∩ petalBlocks := by rw [pair]; simp
  have hq : q ∈ row B x ∩ petalBlocks := by rw [pair]; simp
  have rowSub : row B x ⊆ {0,p,q,i} := by
    intro b hb
    rcases partition_block b with rfl | hb' | rfl | rfl
    · simp
    · have h := mem_inter.mpr ⟨hb,hb'⟩
      rw [pair] at h
      simp only [mem_insert,mem_singleton] at h ⊢
      tauto
    · rcases spares with ⟨rfl,_⟩ | ⟨_,rfl⟩
      · simp
      · exact (lacks (mem_filter.mp hb).2).elim
    · rcases spares with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact (lacks (mem_filter.mp hb).2).elim
      · simp
  have cover : E ⊆ ((B p ∩ E) ∪ (B q ∩ E)) ∪ (B i ∩ E) := by
    intro y hy
    obtain ⟨z,hz⟩ := card_pos.mp (positive_hits cov x y)
    have zy := (mem_filter.mp (mem_inter.mp hz).2).2
    have zx := rowSub (mem_inter.mp hz).1
    simp only [mem_insert,mem_singleton] at zx
    rcases zx with rfl | rfl | rfl | rfl
    · exact ((mem_sdiff.mp hy).2 zy).elim
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨zy,hy⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨zy,hy⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨zy,hy⟩)
  by_contra! many
  have ho : (B i ∩ E).card ≤ 8 := by
    have b := exterior_cap_of_center_points full i
      (show C ∩ B i ⊆ B 0 from fun z hz => (mem_sdiff.mp (mem_inter.mp hz).1).1)
      (inter_subset_right : C ∩ B i ⊆ B i)
    change 3 < (C ∩ B i).card at many
    change (B i ∩ E).card + _ ≤ 12 at b
    omega
  have endpoint (k : Fin 4) (a : Fin 3) (m : petal k a ∈ row B x) :
      (B (petal k a) ∩ E).card + (if k = 0 then 2 else 3) ≤ 12 := by
    let T := nearCopies s ∩ B (petal k a)
    have inT (u : Fin 7) (hu : nearLabel u = k) : s u ∈ T := by
      refine mem_inter.mpr ⟨mem_map.mpr ⟨u,mem_univ _,rfl⟩,?_⟩
      apply (mem_filter.mp (show petal k a ∈ row B (s u) from ?_)).2
      rw [r, hu, ray]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    have sub : ((univ.filter fun u => nearLabel u = k).map s) ⊆ T := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact inT u (mem_filter.mp hu).2
    have count := card_le_card sub
    rw [card_map] at count
    have fixed : (univ.filter fun u => nearLabel u = k).card = if k = 0 then 1 else 2 :=
      (by decide +kernel : ∀ l : Fin 4,
        (univ.filter fun u => nearLabel u = l).card = if l = 0 then 1 else 2) k
    rw [fixed] at count
    have fresh : x ∉ T := fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).1
    have cap := exterior_cap_of_center_points full (petal k a)
      (insert_subset (mem_sdiff.mp hx).1 (inter_subset_left.trans (near_inside r) : T ⊆ B 0))
      (insert_subset (mem_filter.mp m).2 (inter_subset_right : T ⊆ B (petal k a)))
    rw [card_insert_of_notMem fresh] at cap
    change (B (petal k a) ∩ E).card + _ ≤ 12 at cap
    split_ifs at count ⊢ <;> omega
  obtain ⟨k,a,rfl⟩ := partition_petal p (mem_inter.mp hp).2
  obtain ⟨l,b,rfl⟩ := partition_petal q (mem_inter.mp hq).2
  have cp := endpoint k a (mem_inter.mp hp).1
  have cq := endpoint l b (mem_inter.mp hq).1
  have ecard : E.card = 28 := by simp [E,exterior,card_sdiff_of_subset (subset_univ _),full]
  have ecover := (card_le_card cover).trans (card_union_le ..)
  have union := card_union_le (B (petal k a) ∩ E) (B (petal l b) ∩ E)
  have total : 28 ≤ (B (petal k a) ∩ E).card + (B (petal l b) ∩ E).card + (B i ∩ E).card := by omega
  have k0 : k = 0 := by by_contra nk; simp [nk] at cp; split_ifs at cq <;> omega
  have l0 : l = 0 := by
    by_contra nl
    simp [nl] at cq
    split_ifs at cp
    omega
  subst k
  subst l
  simp only [ite_true] at cp cq
  have sat (v : Fin 3) (h : v = a ∨ v = b) : (B (petal 0 v) ∩ E).card = 10 := by
    rcases h with rfl | rfl <;> omega
  have exclusive (v : Fin 3) (hv : v = a ∨ v = b) (z : Point) (hz : z ∈ C)
      (hm : z ∈ B (petal 0 v)) : z = x := by
    by_contra diff
    let T : Finset Point := {x,z,s 0}
    have hx0 : x ≠ s 0 := fun h => (mem_sdiff.mp hx).2 (mem_map.mpr ⟨0,mem_univ _,h.symm⟩)
    have hz0 : z ≠ s 0 := fun h => (mem_sdiff.mp hz).2 (mem_map.mpr ⟨0,mem_univ _,h.symm⟩)
    have dx : x ≠ z := fun eq => diff eq.symm
    have tr : T.card = 3 := by simp [T,dx,hx0,hz0]
    have source : T ⊆ B 0 := by
      refine insert_subset (mem_sdiff.mp hx).1 (insert_subset (mem_sdiff.mp hz).1 ?_)
      exact singleton_subset_iff.mpr (near_inside r (mem_map.mpr ⟨0,mem_univ _,rfl⟩))
    have destination : T ⊆ B (petal 0 v) := by
      refine insert_subset ?_ (insert_subset hm (singleton_subset_iff.mpr ?_))
      · rcases hv with rfl | rfl
        · exact (mem_filter.mp (mem_inter.mp hp).1).2
        · exact (mem_filter.mp (mem_inter.mp hq).1).2
      · apply (mem_filter.mp (show petal 0 v ∈ row B (s 0) from ?_)).2
        rw [r, show nearLabel 0 = 0 by decide,ray]
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    have cap := exterior_cap_of_center_points full (petal 0 v) source destination
    rw [tr] at cap
    change (B (petal 0 v) ∩ E).card + 3 ≤ 12 at cap
    have hh := sat v hv
    omega
  obtain ⟨anch,ar⟩ := near_anchors r
  obtain ⟨wordSize,words,rows,_⟩ := physical_words (fun i => (full i).le) cov anch ar
  have low_avoids (v : Fin 3) (hv : v ≠ a ∧ v ≠ b) (y : Point) (hy : y ∈ W) :
      y ∉ B (petal 0 v) := by
    obtain ⟨u,hu⟩ := card_pos.mp (positive_hits cov x y)
    have uyu := (mem_inter.mp hu).2
    rw [rows ⟨y,hy⟩] at uyu
    obtain ⟨m,_,hm⟩ := mem_image.mp uyu
    have options := rowSub (mem_inter.mp hu).1
    simp only [mem_insert,mem_singleton] at options
    have need : words ⟨y,hy⟩ 0 = a ∨ words ⟨y,hy⟩ 0 = b := by
      rcases options with rfl | rfl | rfl | rfl
      · exact ((by decide +kernel : ∀ m v, petal m v ≠ 0) m _ hm).elim
      · have h := @petal_inj (m,words ⟨y,hy⟩ m) (0,a) hm
        obtain rfl : m = 0 := congrArg Prod.fst h
        exact Or.inl (congrArg Prod.snd h)
      · have h := @petal_inj (m,words ⟨y,hy⟩ m) (0,b) hm
        obtain rfl : m = 0 := congrArg Prod.fst h
        exact Or.inr (congrArg Prod.snd h)
      · rcases spares with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact ((by decide +kernel : ∀ m v, petal m v ≠ 13) m _ hm).elim
        · exact ((by decide +kernel : ∀ m v, petal m v ≠ 14) m _ hm).elim
    intro hyv
    have hit : petal 0 v ∈ row B y := mem_filter.mpr ⟨mem_univ _,hyv⟩
    rw [rows ⟨y,hy⟩] at hit
    have eq := (word_petal (words ⟨y,hy⟩) 0 v).mp hit
    exact need.elim (fun e => hv.1 (eq.symm.trans e)) (fun e => hv.2 (eq.symm.trans e))
  have no_regular (z : Point) (hz : z ∈ regularCenters B s) (diff : z ≠ x) :
      (row B z ∩ petalSet 0).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    have hv : v ≠ a ∧ v ≠ b := by
      constructor <;> intro e
      · exact diff (exclusive v (Or.inl e) z (mem_filter.mp hz).1 (mem_filter.mp (mem_inter.mp hu).1).2)
      · exact diff (exclusive v (Or.inr e) z (mem_filter.mp hz).1 (mem_filter.mp (mem_inter.mp hu).1).2)
    have um : petal 0 v ∈ row B z ∩ petalBlocks :=
      mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_image_of_mem _ (mem_univ (0,v))⟩
    have zdeg : (row B z ∩ petalBlocks).card = 2 := (mem_filter.mp hz).2
    have rest := card_erase_of_mem um
    obtain ⟨u,ueq⟩ := card_eq_one.mp (show ((row B z ∩ petalBlocks).erase (petal 0 v)).card = 1 by omega)
    have uu : u ∈ (row B z ∩ petalBlocks).erase (petal 0 v) := by rw [ueq]; simp
    obtain ⟨j,t,rfl⟩ := partition_petal u (mem_inter.mp (mem_of_mem_erase uu)).2
    have sub : W ⊆ W ∩ B (petal j t) := by
      intro y hy
      obtain ⟨g,hg⟩ := card_pos.mp (positive_hits cov z y)
      obtain ⟨m,_,hm⟩ := mem_image.mp (show g ∈ wordRow (words ⟨y,hy⟩) by
        rw [← rows ⟨y,hy⟩]; exact (mem_inter.mp hg).2)
      have gpetal : g ∈ petalBlocks := mem_image.mpr ⟨(m,words ⟨y,hy⟩ m),mem_univ _,hm⟩
      have gy := (mem_filter.mp (mem_inter.mp hg).2).2
      have ne : g ≠ petal 0 v := fun e => low_avoids v hv y hy (e ▸ gy)
      have hg' := mem_erase.mpr ⟨ne,mem_inter.mpr ⟨(mem_inter.mp hg).1,gpetal⟩⟩
      rw [ueq] at hg'
      exact mem_inter.mpr ⟨hy,mem_singleton.mp hg' ▸ gy⟩
    have bound := (card_le_card sub).trans (symbol_load_le_seven (fun i => (full i).le) cov anch ar j t)
    change 8 ≤ W.card at wordSize
    omega
  let f (z : Point) := (row B z ∩ petalSet 0).card
  have fbound (z : Point) (hz : z ∈ C) (ne : z ≠ x) : f z ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨e,_,rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    have h (d : Fin 3) (hd : petal 0 d ∈ row B z) : d ≠ a ∧ d ≠ b := by
      constructor <;> intro ed
      · exact ne (exclusive d (Or.inl ed) z hz (mem_filter.mp hd).2)
      · exact ne (exclusive d (Or.inr ed) z hz (mem_filter.mp hd).2)
    have ab : a ≠ b := fun eq => pq (congrArg (petal 0) eq)
    have sole : ∀ a b d e : Fin 3, a ≠ b → (d ≠ a ∧ d ≠ b) → (e ≠ a ∧ e ≠ b) → d = e := by decide +kernel
    exact congrArg (petal 0) (sole a b d e ab (h _ (mem_inter.mp hu).1) (h _ (mem_inter.mp hv).1))
  have sub : row B x ∩ petalSet 0 ⊆ row B x ∩ petalBlocks := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_inter.mp hj).2
    exact mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_image_of_mem _ (mem_univ (0,u))⟩
  have fx : f x ≤ 2 := (card_le_card sub).trans degree.le
  have nr : (C \ regularCenters B s).card ≤ 1 := by
    rw [card_sdiff_of_subset (show regularCenters B s ⊆ C from filter_subset _ _)]
    have four := four_regular full cov r
    have five := near_center_card full r
    change C.card = 5 at five
    omega
  have charge (z : Point) (hz : z ∈ C.erase x) :
      f z ≤ if z ∈ regularCenters B s then 0 else 1 := by
    by_cases reg : z ∈ regularCenters B s
    · simpa [reg,f] using (no_regular z reg (mem_erase.mp hz).1).le
    · simpa [reg] using fbound z (mem_erase.mp hz).2 (mem_erase.mp hz).1
  have spend := sum_le_sum charge
  have bill : (∑ z ∈ C.erase x, if z ∈ regularCenters B s then 0 else 1) ≤ 1 := by
    simp_rw [show ∀ z : Point, (if z ∈ regularCenters B s then 0 else 1) =
      if z ∉ regularCenters B s then 1 else 0 by intro z; split_ifs <;> simp_all]
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (card_le_card (show (C.erase x).filter (fun z => z ∉ regularCenters B s) ⊆
      C \ regularCenters B s from fun z hz => mem_sdiff.mpr
      ⟨mem_of_mem_erase (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)).trans nr
  have sum := sum_erase_add C f hx
  have required := singleton_center_mass full cov r
  change 4 ≤ ∑ z ∈ C, f z at required
  omega

#print axioms exclusive_spare_at_most_three
end CoverForty.PencilRows
