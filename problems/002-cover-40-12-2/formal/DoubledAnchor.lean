import ForkPressure

/-! Exact reduction to the eleven blocks outside a doubled rank-four point type. -/
namespace CoverForty.DoubledAnchor
open Finset Incidence

abbrev Signature := Finset (Fin 4)
abbrev Profile := Fin 38 → Signature

def balanced (s : Profile) : Prop :=
  (∀ w, (s w).Nonempty) ∧ ∀ i, (univ.filter fun w => i ∈ s w).card = 10

def residualAt (b : ℕ) (s : Profile) : Prop :=
  ∃ D : Fin b → Finset (Fin 38), (∀ i, (D i).card ≤ 12) ∧
    ∀ u v, u ≠ v → Disjoint (s u) (s v) → ∃ j, u ∈ D j ∧ v ∈ D j

abbrev residual := residualAt 11

private theorem forward (cover : Feasible 40 12 15) : ∃ s, balanced s ∧ residual s := by
  classical
  obtain ⟨B,full,cov,x,hx,y,hy,same⟩ := feasible_iff_with_double.mp cover
  have xy : x ≠ y := (mem_erase.mp hy).1.symm
  let P : Finset Point := {x,y}
  let U := univ \ P
  let A := row B x
  let I := univ \ A
  have cp : P.card = 2 := by simp [P,xy]
  have ca : A.card = 4 := (mem_filter.mp hx).2
  have cu : U.card = 38 := by simp [U,card_sdiff_of_subset (subset_univ P),cp]
  have ci : I.card = 11 := by simp [I,card_sdiff_of_subset (subset_univ A),ca]
  let point := (Fintype.equivFinOfCardEq (show Fintype.card U = 38 by simpa using cu)).symm
  let anchor := (Fintype.equivFinOfCardEq (show Fintype.card A = 4 by simpa using ca)).symm
  let outside := (Fintype.equivFinOfCardEq (show Fintype.card I = 11 by simpa using ci)).symm
  let s (w : Fin 38) := univ.filter fun i : Fin 4 => (point w).val ∈ B (anchor i).val
  let D (j : Fin 11) := univ.filter fun w : Fin 38 => (point w).val ∈ B (outside j).val
  have anchorLoad (i : Fin 4) : P ⊆ B (anchor i).val := by
    have ix := (anchor i).property
    change (anchor i).val ∈ row B x at ix
    have iy := same ▸ ix
    have ax : x ∈ B (anchor i).val := (mem_filter.mp ix).2
    have ay : y ∈ B (anchor i).val := (mem_filter.mp (show (anchor i).val ∈ row B y from iy)).2
    exact insert_subset ax (singleton_subset_iff.mpr ay)
  have mapped (V : Finset Point) :
      ((univ.filter fun w => (point w).val ∈ V).map
        (point.toEmbedding.trans (Function.Embedding.subtype _))) = V \ P := by
    ext t; constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      exact mem_sdiff.mpr ⟨(mem_filter.mp hw).2,(mem_sdiff.mp (point w).property).2⟩
    · intro h
      have ht : t ∈ U := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
      let w := point.symm ⟨t,ht⟩
      have eq : (point w).val = t := by simp [w]
      exact mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_sdiff.mp h).1⟩,eq⟩
  refine ⟨s,⟨?_,?_⟩,D,?_,?_⟩
  · intro w
    have notX : (point w).val ≠ x := by
      have h := (mem_sdiff.mp (point w).property).2
      intro eq; exact h (by simp [P,eq])
    obtain ⟨k,kw,kx⟩ := cov (point w).val x notX
    have ka : k ∈ A := by simp [A,row,kx]
    exact ⟨anchor.symm ⟨k,ka⟩,by simp [s,kw]⟩
  · intro i
    have eq : univ.filter (fun w => i ∈ s w) = univ.filter (fun w => (point w).val ∈ B (anchor i).val) := by
      ext w; simp [s]
    rw [eq,← card_map (point.toEmbedding.trans (Function.Embedding.subtype _)),mapped,
      card_sdiff_of_subset (anchorLoad i),full,cp]
  · intro j
    have h := congrArg Finset.card (mapped (B (outside j).val))
    simp only [card_map] at h
    change (D j).card = _ at h
    rw [h]
    exact (card_le_card sdiff_subset).trans (full _).le
  · intro u v uv dis
    have ne : (point u).val ≠ (point v).val := fun e => uv (point.injective (Subtype.ext e))
    obtain ⟨i,ui,vi⟩ := cov _ _ ne
    have out : i ∉ A := by
      intro inside
      let k := anchor.symm ⟨i,inside⟩
      exact disjoint_left.mp dis (show k ∈ s u by simp [k,s,ui]) (by simp [k,s,vi])
    have hi : i ∈ I := mem_sdiff.mpr ⟨mem_univ _,out⟩
    exact ⟨outside.symm ⟨i,hi⟩,by simp [D,ui],by simp [D,vi]⟩

theorem lift_residual {b : ℕ} {s : Profile} (bal : balanced s) (r : residualAt b s) :
    Feasible 40 12 (4 + b) := by
  classical
  obtain ⟨D,cap,cov⟩ := r
  let P := Fin 38 ⊕ Fin 2
  let I := Fin 4 ⊕ Fin b
  let B : I → Finset P := Sum.elim
    (fun i => ((univ.filter fun w => i ∈ s w).map Function.Embedding.inl) ∪ (univ.map Function.Embedding.inr))
    (fun j => (D j).map Function.Embedding.inl)
  have left (i : Fin 4) (u : Fin 38) (h : i ∈ s u) : Sum.inl u ∈ B (Sum.inl i) :=
    mem_union_left _ (mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have right (i : Fin 4) (v : Fin 2) : Sum.inr v ∈ B (Sum.inl i) :=
    mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
  apply feasible_of_fintypes (P := P) (I := I) (by decide) (by simp [I]) B
  · rintro (i | j)
    · exact (card_union_le _ _).trans (by simp [bal.2])
    · simpa [B] using cap j
  · rintro (u | u) (v | v) ne
    · by_cases d : Disjoint (s u) (s v)
      · obtain ⟨j,uj,vj⟩ := cov u v (fun e => ne (e ▸ rfl)) d
        exact ⟨Sum.inr j,mem_map.mpr ⟨u,uj,rfl⟩,mem_map.mpr ⟨v,vj,rfl⟩⟩
      · obtain ⟨i,iu,iv⟩ := not_disjoint_iff.mp d
        exact ⟨Sum.inl i,left i u iu,left i v iv⟩
    · obtain ⟨i,hi⟩ := bal.1 u
      exact ⟨Sum.inl i,left i u hi,right i v⟩
    · obtain ⟨i,hi⟩ := bal.1 v
      exact ⟨Sum.inl i,right i u,left i v hi⟩
    · exact ⟨Sum.inl 0,right 0 u,right 0 v⟩

theorem feasible_iff_residual : Feasible 40 12 15 ↔ ∃ s, balanced s ∧ residual s :=
  ⟨forward, fun ⟨_,b,r⟩ => lift_residual b r⟩

#print axioms feasible_iff_residual
end CoverForty.DoubledAnchor
