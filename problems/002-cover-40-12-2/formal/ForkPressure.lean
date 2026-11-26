import LowBlock

namespace CoverForty.Incidence
open Finset

private theorem ordinary_price (l h : ℕ) (small : h ≤ 2) :
    5*l+2*h ≤ l*(l+h)+6 := by
  rcases le_or_gt l 4 with lo | lo
  · interval_cases l <;> omega
  · nlinarith [Nat.mul_le_mul_right l (show 5 ≤ l by omega)]

private theorem split_mass (T : Finset Block) {a : Block} (ha : a ∈ T)
    (f : Block → ℕ) (zero : ∀ i ∈ T, i ≠ a → f i = 0) :
    (∑ i ∈ univ \ T, f i) + f a = ∑ i, f i := by
  rw [← sum_sdiff (f := f) (subset_univ T)]
  congr 1
  exact (sum_eq_single a (fun i hi ne => zero i hi ne) (fun h => (h ha).elim)).symm

/-- Price one common-anchor exclusive group against the two forced residual
blocks. An ordinary row charges the low-low and low-high ordered meetings
together. The two forced rows each contain a further point of this anchor. -/
theorem exclusive_group_price {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {x : Point} (rx : rank B x = 4)
    {a : Block} (ax : a ∈ row B x) {F : Finset Block} (fc : F.card = 2)
    (res : F ⊆ univ \ row B x)
    (extra : ∀ i ∈ F, ∃ w ∈ B a ∩ B i, w ∉ anchorGroup B x a)
    (few : ((anchorGroup B x a) \ low B).card ≤ 2) :
    7*(anchorGroup B x a).card ≤
      54 + 3*∑ i ∈ F, (anchorGroup B x a ∩ B i).card := by
  classical
  let G := anchorGroup B x a
  let S := G ∩ low B
  let H := G \ low B
  let R := univ \ row B x
  let l (i : Block) := (S ∩ B i).card
  let h (i : Block) := (H ∩ B i).card
  let k (i : Block) := (B a ∩ B i).card
  let g (i : Block) := (G ∩ B i).card
  have cap (i : Block) := (full i).le
  have ga : G ⊆ B a := filter_subset _ _
  have sr : ∀ w ∈ S, rank B w = 4 := fun _ hw => (mem_filter.mp (mem_inter.mp hw).2).2
  have hr (w : Point) (hw : w ∈ H) : 5 ≤ rank B w := by
    have lo := min_rank cap cov w
    have out := (mem_sdiff.mp hw).2
    simp [low] at out
    omega
  have hs : H.card + S.card = G.card := card_sdiff_add_card_inter G (low B)
  have parts (i : Block) : h i + l i = g i := by
    have d : H ∩ B i = (G ∩ B i) \ low B := by ext w; simp [H]; tauto
    have e : S ∩ B i = (G ∩ B i) ∩ low B := by ext w; simp [S]; tauto
    simpa only [h,l,g,d,e] using card_sdiff_add_card_inter (G ∩ B i) (low B)
  have gk (i : Block) : g i ≤ k i := card_le_card (inter_subset_inter_right ga)
  have small (i : Block) : h i ≤ 2 := (card_le_card inter_subset_left).trans few
  have special (i : Block) (hi : i ∈ F) : g i < k i := by
    obtain ⟨w,hw,ng⟩ := extra i hi
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_right ga,
      fun eq => ng (mem_inter.mp (eq ▸ hw : w ∈ G ∩ B i)).1⟩)
  have zero (W : Finset Point) (sub : W ⊆ G) (i : Block) (ix : i ∈ row B x)
      (ia : i ≠ a) : (W ∩ B i).card = 0 := by
    apply card_eq_zero.mpr
    apply disjoint_iff_inter_eq_empty.mp
    apply disjoint_left.mpr
    intro w hw wi
    have sig := (mem_filter.mp (sub hw)).2.2
    have both : i ∈ row B w ∩ row B x := mem_inter.mpr ⟨by simp [row,wi],ix⟩
    rw [sig,mem_singleton] at both
    exact ia both
  have ssub : S ⊆ G := inter_subset_left
  have hsub : H ⊆ G := sdiff_subset
  have la : l a = S.card := by simp [l,inter_eq_left.mpr (ssub.trans ga)]
  have ha : h a = H.card := by simp [h,inter_eq_left.mpr (hsub.trans ga)]
  have ka : k a = 12 := by simp [k,full]
  have ls := split_mass _ ax l (zero S ssub)
  have ht := split_mass _ ax h (zero H hsub)
  have ct := split_mass _ ax (fun i => l i * k i)
    (fun i ix ia => by simp [l,zero S ssub i ix ia])
  have ml := intersection_mass B S
  have mh := intersection_mass B H
  have mc := low_anchor_moment cap cov (full a) (ssub.trans ga) sr
  change ∑ i, l i * k i ≤ _ at mc
  change ∑ i, l i = _ at ml
  change ∑ i, h i = _ at mh
  rw [sum_congr rfl sr] at ml
  have lower := sum_le_sum hr
  simp only [sum_const,nsmul_eq_mul] at ml lower
  change (∑ i ∈ R, l i) + l a = _ at ls
  change (∑ i ∈ R, h i) + h a = _ at ht
  change (∑ i ∈ R, l i * k i) + l a * k a = _ at ct
  rw [la] at ls ct
  rw [ha] at ht
  rw [ka] at ct
  have cost (i : Block) (hi : i ∈ R) :
      5*l i+2*h i ≤ l i*k i + (if i ∈ F then 3*g i else 6) := by
    by_cases mem : i ∈ F
    · simp only [mem,ite_true]
      have p := parts i
      have lt := special i mem
      by_cases empty : l i = 0
      · simp [empty] at *; omega
      · have big : 2 ≤ k i := by omega
        nlinarith [Nat.mul_le_mul_left (l i) big]
    · simp only [mem,ite_false]
      have p := ordinary_price (l i) (h i) (small i)
      have d := parts i
      have v := gk i
      have bound : l i + h i ≤ k i := by omega
      exact p.trans (by nlinarith [Nat.mul_le_mul_left (l i) bound])
  have summed := sum_le_sum cost
  have bonus : (∑ i ∈ R, if i ∈ F then 3*g i else 6) =
      3*(∑ i ∈ F, g i) + 54 := by
    rw [← sum_sdiff (f := fun i => if i ∈ F then 3*g i else 6) res]
    have out (i : Block) (hi : i ∈ R \ F) :
        (if i ∈ F then 3*g i else 6) = 6 := by simp [(mem_sdiff.mp hi).2]
    have inside (i : Block) (hi : i ∈ F) :
        (if i ∈ F then 3*g i else 6) = 3*g i := by simp [hi]
    have cr : R.card = 11 := by
      simp only [R,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      change 15 - rank B x = 11; omega
    rw [sum_congr rfl out,sum_congr rfl inside,← mul_sum]
    have subR : F ⊆ R := res
    have cd := card_sdiff_of_subset subR
    simp only [sum_const,nsmul_eq_mul]
    change (R \ F).card * 6 + _ = _
    omega
  simp only [sum_add_distrib,← mul_sum,bonus] at summed
  change 7*G.card ≤ 54+3*∑ i ∈ F, g i
  change ∑ i, l i = S.card * 4 at ml
  change H.card * 5 ≤ ∑ x ∈ H, rank B x at lower
  omega

private theorem groups_disjoint (B : Blocks) (x : Point) {i j : Block} (ne : i ≠ j) :
    Disjoint (anchorGroup B x i) (anchorGroup B x j) := by
  refine disjoint_left.mpr fun w wi wj => ?_
  have eq := (mem_filter.mp wi).2.2.symm.trans (mem_filter.mp wj).2.2
  exact ne (singleton_inj.mp eq)

private theorem fork_exclusive_count {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x y z : Point} (rx : rank B x = 4)
    (ty : hits B x y = 3) (tz : hits B x z = 3) (yz : y ≠ z)
    {a b c d : Block} (anchors : row B x = {a,b,c,d}) :
    36 ≤ (anchorGroup B x a).card + (anchorGroup B x b).card +
      (anchorGroup B x c).card + (anchorGroup B x d).card := by
  classical
  let U := (univ : Finset Point).erase x
  let R := (U.erase y).erase z
  have diag : hits B x x = 4 := by simpa [rank,hits] using rx
  have yx : y ≠ x := fun e => by rw [e,diag] at ty; omega
  have zx : z ≠ x := fun e => by rw [e,diag] at tz; omega
  have ym : y ∈ U := by simp [U,yx]
  have zm : z ∈ U.erase y := by simp [U,zx,yz.symm]
  have cr : R.card = 37 := by simp [R,card_erase_of_mem zm,card_erase_of_mem ym,U]
  have budget := row_budget cap cov x
  change (∑ w ∈ U, excess B x w) + 39 + rank B x ≤ _ at budget
  rw [rx,← sum_erase_add (s := U) (f := excess B x) ym,
    ← sum_erase_add (s := U.erase y) (f := excess B x) zm] at budget
  have ey : excess B x y = 2 := by simp [excess,ty]
  have ez : excess B x z = 2 := by simp [excess,tz]
  have left : (∑ w ∈ R, excess B x w) ≤ 1 := by
    change (∑ w ∈ R, excess B x w) + excess B x z + excess B x y + 39 + 4 ≤ 12*4 at budget
    omega
  let good := R.filter fun w => hits B x w = 1
  have bad (w : Point) (hw : w ∈ R \ good) : 1 ≤ excess B x w := by
    have pos := positive_hits cov x w
    have ne : hits B x w ≠ 1 := fun e => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,e⟩)
    unfold excess; omega
  have small := (sum_le_sum bad).trans (sum_le_sum_of_subset (f := excess B x) sdiff_subset)
  have cs : (R \ good).card + good.card = R.card := by
    rw [card_sdiff_of_subset (show good ⊆ R from filter_subset _ _)]; exact Nat.sub_add_cancel
      (card_le_card (show good ⊆ R from filter_subset _ _))
  change (∑ _w ∈ R \ good, 1) ≤ ∑ w ∈ R, excess B x w at small
  simp only [sum_const,nsmul_eq_mul,mul_one] at small
  change (R \ good).card ≤ ∑ w ∈ R, excess B x w at small
  have enough : 36 ≤ good.card := by omega
  let G := anchorGroup B x
  have sub : good ⊆ (G a ∪ G b) ∪ (G c ∪ G d) := by
    intro w hw
    have wr := (mem_filter.mp hw).1
    have wx := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase wr))).1
    obtain ⟨i,eq⟩ := card_eq_one.mp (show (row B w ∩ row B x).card = 1 by
      rw [inter_comm]; exact (mem_filter.mp hw).2)
    have both := mem_inter.mp (eq ▸ mem_singleton_self i : i ∈ row B w ∩ row B x)
    have wi : w ∈ G i := mem_filter.mpr ⟨by simpa [row] using both.1,wx,eq⟩
    have im := both.2
    rw [anchors] at im
    simp only [mem_insert,mem_singleton] at im
    rcases im with rfl | rfl | rfl | rfl <;> simp [wi]
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have h₁ := card_union_le (G a) (G b)
  have h₂ := card_union_le (G c) (G d)
  change 36 ≤ (G a).card + (G b).card + (G c).card + (G d).card
  omega

private theorem forced_slot_count {A C D : Finset Point} {w : Point} {U : Finset Point}
    (sa : A ⊆ U) (sw : w ∈ U) (wa : w ∉ A) (wc : w ∉ C) (wd : w ∉ D)
    (ac : Disjoint A C) (ad : Disjoint A D) (cd : Disjoint C D) :
    A.card + (C ∩ U).card + (D ∩ U).card + 1 ≤ U.card := by
  let T := (A ∪ (C ∩ U)) ∪ (D ∩ U)
  have st : T ⊆ U := union_subset (union_subset sa inter_subset_right) inter_subset_right
  have wt : w ∉ T := by simp [T,wa,wc,wd]
  have count := card_le_card (insert_subset sw st)
  rw [card_insert_of_notMem wt] at count
  have d1 : Disjoint A (C ∩ U) := ac.mono_right inter_subset_left
  have d2 : Disjoint (A ∪ (C ∩ U)) (D ∩ U) := disjoint_union_left.mpr
    ⟨ad.mono_right inter_subset_left,cd.mono inter_subset_left inter_subset_left⟩
  simpa only [T,card_union_of_disjoint d1,card_union_of_disjoint d2] using count

private theorem twenty_high_cap {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (univ \ low B).card ≤ 20 := by
  have pop := (population cap cov).1
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

private theorem few_common_high {B : Blocks} {H G : Finset Point}
    (cap : (univ \ low B).card ≤ 20) (heavy : H ⊆ univ \ low B)
    (large : 18 ≤ H.card) (dis : Disjoint H G) : (G \ low B).card ≤ 2 := by
  have sub : G \ low B ⊆ univ \ low B := fun w hw => mem_sdiff.mpr ⟨mem_univ w,(mem_sdiff.mp hw).2⟩
  have h := card_le_card (union_subset heavy sub)
  rw [card_union_of_disjoint (dis.mono_right (show G \ low B ⊆ G from sdiff_subset))] at h
  omega

private theorem fork_residual {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {x y : Point} (rx : rank B x = 4) (ry : rank B y = 4) (txy : hits B x y = 3)
    {a : Block} (ax : a ∈ row B x) (ay : a ∉ row B y) (big : 9 ≤ (anchorGroup B x a).card) :
    ∃ j, j ∉ row B x ∧ y ∈ B j ∧ anchorGroup B x a ⊆ B j ∧
      (∀ i ∈ row B x, i ≠ a → y ∈ B i) ∧ anchorGroup B x a ⊆ univ \ low B := by
  have cap (i : Block) := (full i).le
  obtain ⟨j,eq⟩ := triple_unique_difference ry txy
  have sj := mem_sdiff.mp (eq ▸ mem_singleton_self j : j ∈ row B y \ row B x)
  have yj : y ∈ B j := by simpa [row] using sj.1
  have ga : anchorGroup B x a ⊆ B a := filter_subset _ _
  have gj := triple_group_forced cov ay eq
  have aj : a ≠ j := fun e => sj.2 (e ▸ ax)
  refine ⟨j,sj.2,yj,gj,?_,?_⟩
  · intro i ix ia
    -- The three shared labels exhaust the three pivot labels other than a.
    have sub : row B x ∩ row B y ⊆ (row B x).erase a := by
      intro k hk
      exact mem_erase.mpr ⟨fun e => ay (e ▸ (mem_inter.mp hk).2),(mem_inter.mp hk).1⟩
    -- Its size is fixed by the other triple partner assumptions at the call site.
    by_contra missing
    have yi : i ∉ row B y := by simpa [row] using missing
    have core := card_le_card (show insert i (row B x ∩ row B y) ⊆ (row B x).erase a from
      insert_subset (mem_erase.mpr ⟨ia,ix⟩) sub)
    rw [card_insert_of_notMem (fun hi => yi (mem_inter.mp hi).2),card_erase_of_mem ax] at core
    change hits B x y + 1 ≤ rank B x - 1 at core
    omega
  · intro w hw
    have high := large_forced_group_rank_five cap full cov aj ga gj (by omega) hw
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => by have r := (mem_filter.mp h).2; change rank B w = 4 at r; omega⟩

theorem no_different_missing_fork {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {x y z : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (rz : rank B z = 4)
    (ty : hits B x y = 3) (tz : hits B x z = 3) (yz : y ≠ z)
    {a b : Block} (ab : a ≠ b) (ax : a ∈ row B x) (bx : b ∈ row B x)
    (ay : a ∉ row B y) (bz : b ∉ row B z) : False := by
  classical
  have cap (i : Block) := (full i).le
  let G := anchorGroup B x
  have ga := fork_anchor_group_bound cap full cov rx ty tz yz ax
  have gb := fork_anchor_group_bound cap full cov rx ty tz yz bx
  have nay : y ∉ B a := by simpa [row] using ay
  have nbz : z ∉ B b := by simpa [row] using bz
  simp only [nay,ite_false,add_zero] at ga
  simp only [nbz,ite_false,add_zero] at gb
  have sizeA : 9 ≤ (G a).card := by dsimp only [G]; split at ga <;> omega
  have sizeB : 9 ≤ (G b).card := by dsimp only [G]; split at gb <;> omega
  have upper := different_missing_group_sum full cov rx ry rz ty tz yz ab ax bx ay bz
  change (G a).card + (G b).card ≤ 19 at upper
  obtain ⟨p,px,yp,ap,sharedY,highA⟩ := fork_residual full cov rx ry ty ax ay sizeA
  obtain ⟨q,qx,zq,bq,sharedZ,highB⟩ := fork_residual full cov rx rz tz bx bz sizeB
  let H := G a ∪ G b
  have ch : H.card = (G a).card + (G b).card := card_union_of_disjoint (groups_disjoint B x ab)
  have big : 18 ≤ H.card := by omega
  have pq : p ≠ q := by
    rintro rfl
    have sub : H ⊆ B p := union_subset ap bq
    have h := card_le_card sub
    rw [full] at h
    omega
  let F : Finset Block := {p,q}
  have fc : F.card = 2 := by simp [F,pq]
  have res : F ⊆ univ \ row B x := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [px]
    · obtain rfl := mem_singleton.mp hi
      simp [qx]
  let T := ((row B x).erase a).erase b
  have bm : b ∈ (row B x).erase a := mem_erase.mpr ⟨ab.symm,bx⟩
  have two : T.card = 2 := by
    simp only [T,card_erase_of_mem bm,card_erase_of_mem ax]
    change rank B x - 1 - 1 = 2; omega
  obtain ⟨c,d,cd,rest⟩ := card_eq_two.mp two
  have common (i : Block) (hi : i ∈ T) : i ∈ row B x ∧ i ≠ a ∧ i ≠ b :=
    ⟨mem_of_mem_erase (mem_of_mem_erase hi),(mem_erase.mp (mem_of_mem_erase hi)).1,
      (mem_erase.mp hi).1⟩
  obtain ⟨cx,ca,cb⟩ := common c (by simp [rest])
  obtain ⟨dx,da,db⟩ := common d (by simp [rest])
  have anchors : row B x = {a,b,c,d} := by
    calc
      row B x = insert a (insert b T) := by simp only [T,insert_erase bm,insert_erase ax]
      _ = _ := by rw [rest]
  have total := fork_exclusive_count cap cov rx ty tz yz anchors
  change 36 ≤ (G a).card + (G b).card + (G c).card + (G d).card at total
  have nonexclusive (w : Point) (t : hits B x w = 3) (i : Block) : w ∉ G i := by
    intro mem
    have eq := (mem_filter.mp mem).2.2
    have card := congrArg Finset.card eq
    rw [inter_comm,card_singleton] at card
    change hits B x w = 1 at card; omega
  have price (i : Block) (ix : i ∈ row B x) (ia : i ≠ a) (ib : i ≠ b) :
      7*(G i).card ≤ 54 + 3*((G i ∩ B p).card + (G i ∩ B q).card) := by
    have dis : Disjoint H (G i) := disjoint_union_left.mpr
      ⟨groups_disjoint B x ia.symm,groups_disjoint B x ib.symm⟩
    have few := few_common_high (twenty_high_cap cap cov) (union_subset highA highB) big dis
    have extra (j : Block) (hj : j ∈ F) : ∃ w ∈ B i ∩ B j, w ∉ anchorGroup B x i := by
      rcases mem_insert.mp hj with rfl | h
      · exact ⟨y,mem_inter.mpr ⟨sharedY i ix ia,yp⟩,nonexclusive y ty i⟩
      · obtain rfl := mem_singleton.mp h
        exact ⟨z,mem_inter.mpr ⟨sharedZ i ix ib,zq⟩,nonexclusive z tz i⟩
    simpa [F,pq,G] using exclusive_group_price full cov rx ix fc res extra few
  have pc := price c cx ca cb
  have pd := price d dx da db
  have sp := forced_slot_count ap yp (nonexclusive y ty a) (nonexclusive y ty c)
    (nonexclusive y ty d) (groups_disjoint B x ca.symm) (groups_disjoint B x da.symm)
    (groups_disjoint B x cd)
  have sq := forced_slot_count bq zq (nonexclusive z tz b) (nonexclusive z tz c)
    (nonexclusive z tz d) (groups_disjoint B x cb.symm) (groups_disjoint B x db.symm)
    (groups_disjoint B x cd)
  change (G a).card + (G c ∩ B p).card + (G d ∩ B p).card + 1 ≤ _ at sp
  change (G b).card + (G c ∩ B q).card + (G d ∩ B q).card + 1 ≤ _ at sq
  rw [full] at sp sq
  omega

/-- Triple-overlap neighbours of a physical low point have the same
membership row. This is a matching statement on distinct membership types. -/
theorem triple_partners_equal {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {x y z : Point}
    (rx : rank B x = 4) (ry : rank B y = 4) (rz : rank B z = 4)
    (ty : hits B x y = 3) (tz : hits B x z = 3) : row B y = row B z := by
  by_cases yz : y = z
  · rw [yz]
  have missed (w : Point) (hit : hits B x w = 3) : ∃ i ∈ row B x, i ∉ row B w := by
    obtain ⟨i,e⟩ := triple_unique_difference rx
      (show hits B w x = 3 by simpa [hits,inter_comm] using hit)
    exact ⟨i,mem_sdiff.mp (e ▸ mem_singleton_self i : i ∈ row B x \ row B w)⟩
  obtain ⟨a,ax,ay⟩ := missed y ty
  obtain ⟨b,bx,bz⟩ := missed z tz
  by_cases ab : a = b
  · subst b
    exact same_missing_triple_rows full cov rx ry rz ty tz yz ax ay bz
  · exact (no_different_missing_fork full cov rx ry rz ty tz yz ab ax bx ay bz).elim

theorem full_cover_has_double {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : ∃ x ∈ low B, ∃ y ∈ (low B).erase x, row B x = row B y := by
  rcases full_cover_remaining_cases full cov with dup | ⟨x,hx,y,hy,z,hz,yz,ty,tz,a,ax,b,bx,ab,ay,bz,_⟩
  · exact dup
  · exact (no_different_missing_fork full cov (mem_filter.mp hx).2
      (mem_filter.mp (mem_of_mem_erase hy)).2 (mem_filter.mp (mem_of_mem_erase hz)).2
      ty tz yz ab ax bx ay bz).elim

/-- Padding preserves feasibility. Every fifteen-block counterexample can
therefore be represented by a full cover with a doubled rank-four type. -/
theorem feasible_iff_with_double : Feasible 40 12 15 ↔ ∃ B : Blocks,
    (∀ i, (B i).card = 12) ∧ L14.CoversPairs B ∧
    ∃ x ∈ low B, ∃ y ∈ (low B).erase x, row B x = row B y := by
  constructor
  · intro h
    obtain ⟨B,full,cov,_⟩ := feasible_remaining_cases.mp h
    exact ⟨B,full,cov,full_cover_has_double full cov⟩
  · rintro ⟨B,full,cov,_⟩
    exact ⟨B,fun i => (full i).le,cov⟩

#print axioms exclusive_group_price
#print axioms triple_partners_equal
#print axioms feasible_iff_with_double
end CoverForty.Incidence
