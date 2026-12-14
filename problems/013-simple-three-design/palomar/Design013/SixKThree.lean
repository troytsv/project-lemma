module

public import Design013.SixMarked
public import Design013.OutsideMoment
public import Design013.SixExteriorCounts

@[expose] public section

open Finset Design16.FourthOrder.SixMarked
namespace Design16.FourthOrder

private theorem range_local (F : Finset Points) (K Z : Points) (x y z : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hz : z ∉ K)
    (xz : x ≠ z) (yz : y ≠ z)
    (high : ∀ B ∈ F, 4 < (K ∩ B).card → B = insert x K ∨ B = insert y K)
    (alone : avoid (bucket F K 0) x y = {Z})
    (cover₁ : avoid (bucket F K 1) x y = ∅)
    (cover₂ : avoid (bucket F K 2) x y = ∅)
    (joint₀ : n F K 0 {x,y} = 0) (joint₁ : n F K 1 {x,y} = 0)
    (jx : n F K 4 {x} = 0) (jy : n F K 4 {y} = 0) :
    n F K 4 {z} + n F K 2 {x,y,z} = 3 + 3*(if z ∈ Z then 1 else 0) := by
  classical
  have bz (B : Points) (hB : B ∈ F) (h : z ∈ B) : (K ∩ B).card ≤ 4 := by
    by_contra! gt
    rcases high B hB gt with rfl | rfl <;> simp [Ne.symm xz,Ne.symm yz,hz] at h
  have zm := outside_point_moment F K z sz bal hk hz bz
  have zq := outside_point_second_moment F K z sz bal hk hz bz
  have xm := outside_pair_moment F K x z sz bal hk hx hz xz (fun B hb _ hz' => bz B hb hz')
  have ym := outside_pair_moment F K y z sz bal hk hy hz yz (fun B hb _ hz' => bz B hb hz')
  have h0 := split_xy (bucket F K 0) x y {z}
  have h1 := split_xy (bucket F K 1) x y {z}
  have h2 := split_xy (bucket F K 2) x y {z}
  rw [alone,singleton_hit] at h0
  simp only [singleton_subset_iff] at h0
  rw [cover₁] at h1
  rw [cover₂] at h2
  have z0 := restrict_le (bucket F K 0) (R := {x,y}) (Q := {x,y,z}) (by simp)
  have z1 := restrict_le (bucket F K 1) (R := {x,y}) (Q := {x,y,z}) (by simp)
  have x4 := restrict_le (bucket F K 4) (R := {x}) (Q := {x,z}) (by simp)
  have y4 := restrict_le (bucket F K 4) (R := {y}) (Q := {y,z}) (by simp)
  simp only [n, hit, bucket, outside_count, filter_filter, singleton_subset_iff,
    insert_subset_iff, filter_empty, card_empty, and_comm (a := (K ∩ _).card = _)] at *
  omega

theorem no_six_three (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (xy : x ≠ y)
    (high : ∀ B ∈ F, 4 < (K ∩ B).card → B = insert x K ∨ B = insert y K)
    (kz : n F K 0 ∅ = 3) (ko : n F K 1 ∅ = 6)
    (kt : n F K 2 ∅ = 18) (kf : n F K 4 ∅ = 3)
    (ez : n F K 0 {x} + n F K 0 {y} = 2)
    (eo : n F K 1 {x} + n F K 1 {y} = 6)
    (etwo : n F K 2 {x} + n F K 2 {y} = 30)
    (jx : n F K 4 {x} = 0) (jy : n F K 4 {y} = 0)
    (joint₀ : n F K 0 {x,y} = 0) (joint₁ : n F K 1 {x,y} = 0)
    (joint₂ : n F K 2 {x,y} = 12) : False := by
  classical
  have split0 (i : ℕ) := split_xy (bucket F K i) x y ∅
  simp only [empty_hit, insert_empty_eq] at split0
  simp only [n, empty_hit] at kz ko kt kf
  change hit _ _ + hit _ _ = _ at ez eo etwo
  change hit _ _ = _ at joint₀ joint₁ joint₂
  have s0 := split0 0
  have s1 := split0 1
  have s2 := split0 2
  have only : (avoid (bucket F K 0) x y).card = 1 := by omega
  obtain ⟨Z,alone⟩ := card_eq_one.mp only
  have cover₁ : avoid (bucket F K 1) x y = ∅ := card_eq_zero.mp (by omega)
  have cover₂ : avoid (bucket F K 2) x y = ∅ := card_eq_zero.mp (by omega)
  have hZ : Z ∈ avoid (bucket F K 0) x y := alone ▸ mem_singleton_self _
  obtain ⟨zb,zx,zy⟩ := mem_filter.mp hZ
  obtain ⟨zF,zK⟩ := mem_filter.mp zb
  have zK' : Disjoint K Z := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zK)
  have zcard := sz Z zF
  let O : Points := univ \ insert x (insert y K)
  have oc : O.card = 8 := exterior_card K x y hk hx hy xy
  have zo : Z ⊆ O := by
    intro u hu
    simp only [O,mem_sdiff,mem_univ,true_and,mem_insert,not_or]
    exact ⟨fun eq => zx (eq ▸ hu), fun eq => zy (eq ▸ hu),
      fun h => Finset.disjoint_left.mp zK' h hu⟩
  have hc : (O \ Z).card = 1 := by rw [card_sdiff_of_subset zo, oc,zcard]
  obtain ⟨p,op⟩ := card_eq_one.mp hc
  have pd : p ∈ O \ Z := op ▸ mem_singleton_self _
  obtain ⟨po,pz⟩ := mem_sdiff.mp pd
  have extpt (u : Fin 16) (hu : u ∈ O) : u ∉ K ∧ x ≠ u ∧ y ≠ u := by
    simp only [O,mem_sdiff,mem_univ,true_and,mem_insert,not_or] at hu
    exact ⟨hu.2.2,Ne.symm hu.1,Ne.symm hu.2.1⟩
  have bz (u : Fin 16) (hu : u ∈ O) (B : Points) (hb : B ∈ F) (huB : u ∈ B) :
      (K ∩ B).card ≤ 4 := by
    obtain ⟨uk,xu,yu⟩ := extpt u hu
    by_contra! gt
    rcases high B hb gt with rfl | rfl <;> simp [Ne.symm xu,Ne.symm yu,uk] at huB
  have localEq (u : Fin 16) (hu : u ∈ O) := range_local F K Z x y u sz bal hk hx hy
    (extpt u hu).1 (extpt u hu).2.1 (extpt u hu).2.2 high alone cover₁ cover₂ joint₀ joint₁ jx jy
  have localRange (u : Fin 16) (hu : u ∈ O) := triple_range F K x y u sz bal xy
    (extpt u hu).2.1 (extpt u hu).2.2 joint₂
  have no4p : n F K 4 {p} = 0 := by
    have h := localEq p po
    simp [pz] at h
    have q := (localRange p po).1
    omega
  have pt (u : Fin 16) (hu : u ∈ O) :
      n F K 1 {u} + 3*n F K 0 {u} + n F K 4 {u} = 12 := by
    simpa only [n,hit,bucket,filter_filter,singleton_subset_iff,and_comm] using
      outside_point_moment F K u sz bal hk (extpt u hu).1 (bz u hu)
  have missZ : Z ∈ (bucket F K 0).filter fun B => p ∉ B := mem_filter.mpr ⟨zb,pz⟩
  have mspos := card_pos.mpr ⟨Z,missZ⟩
  have e0 := split_p (bucket F K 0) p ∅
  have e1 := split_p (bucket F K 1) p ∅
  simp only [empty_hit, insert_empty_eq] at e0 e1
  have peq := pt p po
  change hit _ _ + 3*hit _ _ + hit _ _ = 12 at peq
  change hit _ _ = 0 at no4p
  have p0 : hit (bucket F K 0) {p} = 2 := by omega
  have p1 : hit (bucket F K 1) {p} = 6 := by omega
  have justZ : ((bucket F K 0).filter fun B => p ∉ B) = {Z} :=
    eq_singleton_iff_unique_mem.mpr ⟨missZ, fun B hb => by
      have one : ((bucket F K 0).filter fun C => p ∉ C).card = 1 := by omega
      obtain ⟨D,hD⟩ := card_eq_one.mp one
      rw [hD,mem_singleton] at hb missZ
      exact hb.trans missZ.symm⟩
  have none : ((bucket F K 1).filter fun B => p ∉ B) = ∅ := card_eq_zero.mp (by omega)
  have boundAt (z : Fin 16) (hz : z ∈ Z) : 4 ≤ n F K 0 {z} + n F K 4 {z} := by
    have zp : p ≠ z := fun e => pz (e ▸ hz)
    have t := pt z (zo hz)
    have h := localEq z (zo hz)
    simp [hz] at h
    have q := (localRange z (zo hz)).2
    have rp := split_p (bucket F K 0) p {z}
    have tp := split_p (bucket F K 1) p {z}
    rw [justZ,singleton_hit] at rp
    simp only [singleton_subset_iff,hz,ite_true] at rp
    rw [none] at tp
    have cp := restrict_le (bucket F K 4) (R := {p}) (Q := {p,z}) (by simp)
    have pair := outside_pair_moment F K p z sz bal hk (extpt p po).1 (extpt z (zo hz)).1 zp
      (fun B hb _ hzB => bz z (zo hz) B hb hzB)
    simp only [n,hit,bucket,outside_count,filter_filter,singleton_subset_iff,
      insert_subset_iff,filter_empty,card_empty,and_comm (a := (K ∩ _).card = _)] at *
    omega
  have cap0 (B : Points) (hb : B ∈ bucket F K 0) (hne : B ≠ Z) : (B ∩ Z).card ≤ 5 := by
    have hp : p ∈ B := by
      by_contra no
      exact hne (mem_singleton.mp (justZ ▸ mem_filter.mpr ⟨hb,no⟩))
    have ep : x ∈ B ∨ y ∈ B := by
      by_contra! neither
      exact hne (mem_singleton.mp (alone ▸ mem_filter.mpr ⟨hb,neither⟩))
    obtain ⟨q,hqB,hqZ,hqp⟩ : ∃ q ∈ B, q ∉ Z ∧ q ≠ p := by
      rcases ep with a | a
      · exact ⟨x,a,zx,(extpt p po).2.1⟩
      · exact ⟨y,a,zy,(extpt p po).2.2⟩
    have sub : ({q,p} : Points) ⊆ B \ Z :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hqB,hqZ⟩, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hp,pz⟩)⟩
    have c := card_le_card sub
    rw [card_pair hqp] at c
    have sum := card_sdiff_add_card_inter B Z
    have bc := sz B (mem_filter.mp hb).1
    omega
  have cap4 (B : Points) (hb : B ∈ bucket F K 4) : (B ∩ Z).card ≤ 3 := by
    have ht := (mem_filter.mp hb).2
    have bc := sz B (mem_filter.mp hb).1
    have sub : B ∩ Z ⊆ B \ K := by
      intro u hu
      exact mem_sdiff.mpr ⟨(mem_inter.mp hu).1, fun hk' =>
        Finset.disjoint_left.mp zK' hk' (mem_inter.mp hu).2⟩
    have h := card_le_card sub
    have sum := card_sdiff_add_card_inter B K
    rw [inter_comm B K] at sum
    omega
  have sum0 : (∑ B ∈ bucket F K 0, (B ∩ Z).card) ≤ 17 := by
    rw [← add_sum_erase _ _ zb]
    simp only [inter_self,zcard]
    have term : (∑ B ∈ (bucket F K 0).erase Z, (B ∩ Z).card) ≤
        ∑ _B ∈ (bucket F K 0).erase Z, 5 := by
      apply sum_le_sum
      intro B hb
      exact cap0 B (mem_erase.mp hb).2 (mem_erase.mp hb).1
    norm_num [card_erase_of_mem zb,kz] at term
    omega
  have sum4 := sum_le_sum cap4
  have lower := sum_le_sum boundAt
  simp only [n,hit,singleton_subset_iff,sum_add_distrib,trace_sum,
    sum_const,nsmul_eq_mul,zcard,kf] at lower sum4
  omega

end Design16.FourthOrder
