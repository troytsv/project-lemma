module

public import Design013.OutsideMoment
public import Design013.SixExteriorCounts
public import Design013.Endpoint

@[expose] public section

open Finset
namespace Design16.FourthOrder.SixAsym

private theorem count_mono (F : Finset Points) (K : Points) (j : ℕ)
    {R Q : Points} (h : R ⊆ Q) : outside_count F K Q j ≤ outside_count F K R j := by
  exact card_le_card fun B hB => by
    obtain ⟨hF, hQ, hj⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hF, h.trans hQ, hj⟩

private theorem core_bounded (F : Finset Points) (K O : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F)
    (hO : O = (univ : Points) \ insert x (insert y K)) :
    ∀ z ∈ O, ∀ D ∈ F, z ∈ D → (K ∩ D).card ≤ 4 := by
  let A := insert x K
  let B := insert y K
  have ab : A ≠ B := by
    intro eq
    have h : x ∈ B := eq ▸ mem_insert_self _ _
    simp [B, hxy, hx] at h
  have overlap (D : Points) (hD : D ∈ F) (hd : K ⊆ D) (hne : D ≠ A) :
      (D ∩ A).card = 6 := by
    have sub : K ⊆ D ∩ A := subset_inter hd (subset_insert x K)
    have lower := card_le_card sub
    have hi : (D ∩ A).card < 7 := by
      rw [← sz A ha]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
      intro eq
      apply hne
      exact (eq_of_subset_of_card_le (eq ▸ inter_subset_left) (by rw [sz A ha, sz D hD])).symm
    omega
  have two : F.filter (K ⊆ ·) = {A, B} := by
    ext D
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hD, hd⟩
      by_cases hne : D = A
      · exact Or.inl hne
      apply Or.inr
      have bound := Design16.SixMatching.physical_degree_le_one F sz bal A ha
      apply card_le_one.mp bound D
        (mem_filter.mpr ⟨hD, overlap D hD hd hne⟩) B
        (mem_filter.mpr ⟨hb, overlap B hb (subset_insert _ _) ab.symm⟩)
    · rintro (rfl | rfl)
      · exact ⟨ha, subset_insert _ _⟩
      · exact ⟨hb, subset_insert _ _⟩
  have hcore : (F.filter (K ⊆ ·)).card = 2 := by rw [two, card_pair ab]
  intro z hz D hD hzD
  have nofive := doubled_six_no_five_overlap F K D sz bal hk hcore hD
  have hi : (K ∩ D).card ≤ 6 := by
    simpa [hk] using card_le_card (inter_subset_left : K ∩ D ⊆ K)
  have nA : z ∉ A := by
    rw [hO] at hz
    intro h
    apply (mem_sdiff.mp hz).2
    rcases mem_insert.mp h with e | m
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_insert_of_mem m)
  have nB : z ∉ B := by
    rw [hO] at hz
    exact fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
  have nosix : (K ∩ D).card ≠ 6 := by
    intro eq
    have ee : K ∩ D = K := eq_of_subset_of_card_le inter_subset_left (by rw [eq,hk])
    have he := mem_filter.mpr ⟨hD, inter_eq_left.mp ee⟩
    rw [two] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact nA hzD
    · exact nB hzD
  omega

private theorem exterior_common_point (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y)
    (hzero : outside_count F K ∅ 0 = 4) (hxzero : outside_count F K {x} 0 = 1)
    (hyzero : outside_count F K {y} 0 = 2) (hxyzero : outside_count F K {x,y} 0 = 0) :
    ∃ z ∈ (univ : Points) \ insert x (insert y K),
      ∀ B ∈ F, (K ∩ B).card = 0 → z ∈ B := by
  let O := (univ : Points) \ insert x (insert y K)
  let S := F.filter fun B => (K ∩ B).card = 0
  let X := S.filter fun B => x ∈ B
  let Y := S.filter fun B => y ∈ B
  have sS : S.card = 4 := by simpa [S, outside_count] using hzero
  have sX : X.card = 1 := by
    simpa [X, S, outside_count, filter_filter, and_comm] using hxzero
  have sY : Y.card = 2 := by
    simpa [Y, S, outside_count, filter_filter, and_comm] using hyzero
  have never (B : Points) (hB : B ∈ S) (hxb : x ∈ B) (hyb : y ∈ B) : False := by
    have hm : B ∈ F.filter (fun D => ({x,y} : Points) ⊆ D ∧ (K ∩ D).card = 0) := by
      obtain ⟨hb, hz⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hb, insert_subset_iff.mpr ⟨hxb,singleton_subset_iff.mpr hyb⟩, hz⟩
    have hpos := card_pos.mpr ⟨B,hm⟩
    change 0 < outside_count F K {x,y} 0 at hpos
    omega
  have disj : Disjoint X Y := by
    refine disjoint_left.mpr fun B hxb hyb => ?_
    exact never B (mem_filter.mp hxb).1 (mem_filter.mp hxb).2 (mem_filter.mp hyb).2
  have subU : X ∪ Y ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have sU : (X ∪ Y).card = 3 := by rw [card_union_of_disjoint disj, sX, sY]
  have sZ : (S \ (X ∪ Y)).card = 1 := by rw [card_sdiff_of_subset subU, sS, sU]
  obtain ⟨Z, hZ⟩ := card_eq_one.mp sZ
  have hZmem : Z ∈ S \ (X ∪ Y) := hZ ▸ mem_singleton_self _
  have hZS := (mem_sdiff.mp hZmem).1
  have hZout : Z ⊆ O := by
    intro z hz
    have zK : z ∉ K := by
      intro hzK
      have hm : z ∈ K ∩ Z := mem_inter.mpr ⟨hzK,hz⟩
      have hp := card_pos.mpr ⟨z,hm⟩
      exact (Nat.not_lt_zero 0) ((mem_filter.mp hZS).2 ▸ hp)
    have zx : z ≠ x := by
      intro eq
      have mx : Z ∈ X := mem_filter.mpr ⟨hZS, eq ▸ hz⟩
      exact (mem_sdiff.mp hZmem).2 (mem_union_left _ mx)
    have zy : z ≠ y := by
      intro eq
      have my : Z ∈ Y := mem_filter.mpr ⟨hZS, eq ▸ hz⟩
      exact (mem_sdiff.mp hZmem).2 (mem_union_right _ my)
    simp [O, zx, zy, zK]
  have zcard := sz Z (mem_filter.mp hZS).1
  have Ocard : O.card = 8 := exterior_card K x y hk hx hy hxy
  have lower (B : Points) (hB : B ∈ S) : 5 + (if B = Z then 2 else 0) ≤ (B ∩ Z).card := by
    by_cases h : B = Z
    · simp [h,zcard]
    simp only [h, ite_false, Nat.add_zero]
    have hBunion : B ∈ X ∪ Y := by
      by_contra nh
      have hm := mem_sdiff.mpr ⟨hB, nh⟩
      rw [hZ] at hm
      exact h (mem_singleton.mp hm)
    have extB : (B ∩ O).card = 6 := by
      have cardB := sz B (mem_filter.mp hB).1
      have coreB : (B ∩ K).card = 0 := by simpa [inter_comm B K] using (mem_filter.mp hB).2
      have mass := exterior_trace_add B K x y hx hy hxy
      change (B ∩ O).card + _ + _ + _ = _ at mass
      have mark : (x ∈ B ∧ y ∉ B) ∨ (y ∈ B ∧ x ∉ B) := by
        rcases mem_union.mp hBunion with mx | my
        · have hp := (mem_filter.mp mx).2
          exact Or.inl ⟨hp, fun hpy => never B hB hp hpy⟩
        · have hp := (mem_filter.mp my).2
          exact Or.inr ⟨hp, fun hpx => never B hB hpx hp⟩
      rcases mark with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · simpa [coreB,hp,hq,cardB] using mass
      · simpa [coreB,hp,hq,cardB] using mass
    have hi := card_le_card (union_subset (inter_subset_right : B ∩ O ⊆ O) hZout)
    have hh := card_union_add_card_inter (B ∩ O) Z
    have eq : (B ∩ O) ∩ Z = B ∩ Z := by rw [inter_assoc, inter_eq_right.mpr hZout]
    rw [eq] at hh
    omega
  have total : 22 ≤ ∑ B ∈ S, (B ∩ Z).card := by
    have h := sum_le_sum lower
    have e : (∑ B ∈ S, (5 + if B = Z then 2 else 0)) = 22 := by
      rw [sum_add_distrib]
      simp [sS,hZS]
    exact e ▸ h
  rw [← trace_sum] at total
  by_contra! no
  have capPoint (z : Fin 16) (hz : z ∈ Z) : (S.filter fun B => z ∈ B).card ≤ 3 := by
    have miss : ∃ B ∈ S, z ∉ B := by
      obtain ⟨B, hB, b0, noZ⟩ := no z (hZout hz)
      exact ⟨B, mem_filter.mpr ⟨hB,b0⟩, noZ⟩
    obtain ⟨B,hB,noZ⟩ := miss
    have hs : S.filter (z ∈ ·) ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _, fun eq => by
        have h' : B ∈ S.filter (z ∈ ·) := eq.symm ▸ hB
        exact noZ (mem_filter.mp h').2⟩
    have hc := card_lt_card hs
    omega
  have upper := sum_le_sum capPoint
  simp only [sum_const, nsmul_eq_mul, zcard] at upper
  omega

/-- Exclude the ordered asymmetric four-zero-layer profile. -/
theorem exclude (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F)
    (hzero : outside_count F K ∅ 0 = 4) (hxzero : outside_count F K {x} 0 = 1)
    (hyzero : outside_count F K {y} 0 = 2) (hxyzero : outside_count F K {x,y} 0 = 0) : False := by
  obtain ⟨z, hz, hzall⟩ := exterior_common_point F K x y sz hk hx hy hxy
    hzero hxzero hyzero hxyzero
  have hh : z ≠ x ∧ z ≠ y ∧ z ∉ K := by
    simpa only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] using hz
  obtain ⟨hzx,hzy,hzk⟩ := hh
  have bounded := core_bounded F K _ x y sz bal hk hx hxy ha hb rfl z hz
  have zeroinsert (R : Points) : outside_count F K (insert z R) 0 = outside_count F K R 0 := by
    unfold outside_count
    congr 1
    ext B
    simp only [mem_filter, insert_subset_iff]
    tauto
  have zzero : outside_count F K {z} 0 = 4 := (zeroinsert ∅).trans hzero
  have xzzero : outside_count F K {x,z} 0 = 1 := by
    change outside_count F K (insert x (insert z ∅)) 0 = 1
    rw [insert_comm x z]
    exact (zeroinsert {x}).trans hxzero
  have yzzero : outside_count F K {y,z} 0 = 2 := by
    change outside_count F K (insert y (insert z ∅)) 0 = 2
    rw [insert_comm y z]
    exact (zeroinsert {y}).trans hyzero
  have eqpoint : outside_count F K {z} 1 + 3 * outside_count F K {z} 0 +
      outside_count F K {z} 4 = 12 := by
    simpa only [outside_count, singleton_subset_iff] using outside_point_moment F K z sz bal hk hzk bounded
  have n1 : outside_count F K {z} 1 = 0 := by omega
  have n4 : outside_count F K {z} 4 = 0 := by omega
  have eqtwo := outside_point_second_moment F K z sz bal hk hzk bounded
  have ztwo : outside_count F K {z} 2 = 9 := by omega
  have pair_count (p : Fin 16) (hp : p ∉ K) (hpz : p ≠ z) :
      outside_count F K {p,z} 2 + 3 * outside_count F K {p,z} 0 = 12 := by
    have pn1 := count_mono F K 1 (R := {z}) (Q := {p,z}) (by simp)
    have pn4 := count_mono F K 4 (R := {z}) (Q := {p,z}) (by simp)
    have eq := outside_pair_moment F K p z sz bal hk hp hzk hpz
      (fun B hB _ hzB => bounded B hB hzB)
    omega
  have xztwo : outside_count F K {x,z} 2 = 9 := by
    have h := pair_count x hx hzx.symm
    omega
  have yztwo : outside_count F K {y,z} 2 = 6 := by
    have h := pair_count y hy hzy.symm
    omega
  let X := F.filter fun B => ({x,z} : Points) ⊆ B ∧ (K ∩ B).card = 2
  let Y := F.filter fun B => ({y,z} : Points) ⊆ B ∧ (K ∩ B).card = 2
  have union : X ∪ Y ⊆ F.filter (fun B => ({z} : Points) ⊆ B ∧ (K ∩ B).card = 2) := by
    intro B hB
    simp only [X, Y, mem_union, mem_filter, insert_subset_iff, singleton_subset_iff] at hB ⊢
    tauto
  have inter : X ∩ Y ⊆ F.filter (({x,y,z} : Points) ⊆ ·) := by
    intro B hB
    simp only [X, Y, mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff] at hB ⊢
    tauto
  have u := card_le_card union
  have i := card_le_card inter
  have eq := card_union_add_card_inter X Y
  have tri := bal {x,y,z} (by simp [hxy,hzx.symm,hzy.symm])
  change (X ∪ Y).card ≤ outside_count F K {z} 2 at u
  change X.card = 9 at xztwo
  change Y.card = 6 at yztwo
  omega

end Design16.FourthOrder.SixAsym
