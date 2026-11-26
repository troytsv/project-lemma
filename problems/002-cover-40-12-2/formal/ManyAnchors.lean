import CleanAnchors

/-! Clean rows relative to a finite family of doubled rank-four types. -/
namespace CoverForty.Incidence

open Finset

noncomputable def cleanAgainst (B : Blocks) (D : Finset (Finset Block)) : Finset Point := by
  classical
  exact (low B).filter fun x => ∀ T ∈ D, (T ∩ row B x).card = 1

theorem mem_cleanAgainst {B : Blocks} {D : Finset (Finset Block)} {x : Point} :
    x ∈ cleanAgainst B D ↔ x ∈ low B ∧ ∀ T ∈ D, (T ∩ row B x).card = 1 := by
  classical
  simp [cleanAgainst]

private theorem one_anchor_loss {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {T : Finset Block} (hT : T ∈ ElevenCore.doubledTypes B) :
    ((low B).filter fun x => (T ∩ row B x).card ≠ 1).card ≤ 4 := by
  obtain ⟨four,p,q,ne,hp,hq⟩ := ElevenCore.mem_doubledTypes.mp hT
  let S := ((low B).erase p).erase q
  have pout : p ∉ S := by simp [S]
  have qout : q ∉ S := by simp [S]
  have rp : rank B p = 4 := by simp [rank,hp,four]
  let F := S.filter fun x => hits B p x ≠ 1
  have small : F.card ≤ 2 := anchor_exception_count cap cov rp ne (hq.trans hp.symm) pout qout
  have sub : ((low B).filter fun x => (T ∩ row B x).card ≠ 1) ⊆ insert p (insert q F) := by
    intro x hx
    obtain ⟨hl,hb⟩ := mem_filter.mp hx
    by_cases xp : x = p
    · simp [xp]
    by_cases xq : x = q
    · simp [xq]
    have xs : x ∈ S := by simp [S,xp,xq,hl]
    have xf : x ∈ F := mem_filter.mpr ⟨xs,by simpa [hits,hp] using hb⟩
    simp [xf]
  have bound := card_le_card sub
  rw [card_insert_of_notMem (by simp [F,pout,ne]), card_insert_of_notMem (by simp [F,qout])] at bound
  omega

theorem cleanAgainst_loss {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {D : Finset (Finset Block)}
    (hD : D ⊆ ElevenCore.doubledTypes B) :
    (low B).card ≤ (cleanAgainst B D).card + 4 * D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cleanAgainst]
  | @insert T D out ih =>
    have hd : D ⊆ ElevenCore.doubledTypes B := (subset_insert _ _).trans hD
    have lowOld := ih hd
    have loss := one_anchor_loss cap cov (hD (mem_insert_self _ _))
    have sub : cleanAgainst B (insert T D) ⊆ cleanAgainst B D := by
      intro x hx
      obtain ⟨hl,h⟩ := mem_cleanAgainst.mp hx
      exact mem_cleanAgainst.mpr ⟨hl,fun A ha => h A (mem_insert_of_mem ha)⟩
    have lost : cleanAgainst B D \ cleanAgainst B (insert T D) ⊆
        (low B).filter fun x => (T ∩ row B x).card ≠ 1 := by
      intro x hx
      obtain ⟨old,noNew⟩ := mem_sdiff.mp hx
      obtain ⟨hl,h⟩ := mem_cleanAgainst.mp old
      apply mem_filter.mpr
      refine ⟨hl,fun he => noNew (mem_cleanAgainst.mpr ⟨hl,?_⟩)⟩
      intro A ha
      rcases mem_insert.mp ha with rfl | ha
      · exact he
      · exact h A ha
    have bound := (card_le_card lost).trans loss
    have parts := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem out]
    omega

theorem cleanAgainst_singleton {B : Blocks} {x : Point}
    (hx : x ∈ cleanAgainst B (ElevenCore.doubledTypes B)) :
    row B x ∉ ElevenCore.doubledTypes B := by
  intro dup
  have meet := (mem_cleanAgainst.mp hx).2 (row B x) dup
  have four := (mem_filter.mp (mem_cleanAgainst.mp hx).1).2
  simp [rank] at four meet
  omega

private theorem find_linear_partner {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {C : Finset Point} (hc : 7 ≤ C.card)
    {x : Point} (hx : x ∈ C) (rk : rank B x = 4) :
    ∃ y ∈ C.erase x, hits B x y = 1 := by
  by_contra! h
  have lb : (C.erase x).card ≤ ∑ y ∈ C.erase x, excess B x y := by
    simpa using (sum_le_sum (s := C.erase x) (f := fun _ => 1) (g := excess B x) (fun y hy => by
      have pos := positive_hits cov x y
      have bad := h y hy
      unfold excess
      omega))
  have ub := sum_le_sum_of_subset (f := excess B x) (erase_subset_erase x (subset_univ C))
  have budget := row_budget cap cov x
  rw [card_erase_of_mem hx] at lb
  omega

structure MarkedLowFamily (B : Blocks) (k d : ℕ) where
  p : Fin k → Point
  rank_four : ∀ i, rank B (p i) = 4
  linear : ∀ i j, i ≠ j → hits B (p i) (p j) = 1
  doubled : ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i.val < d

theorem MarkedLowFamily.rows_injective {B : Blocks} {k d : ℕ}
    (f : MarkedLowFamily B k d) : Function.Injective (fun i => row B (f.p i)) := by
  intro i j same
  by_contra ne
  have hit := f.linear i j ne
  have four := f.rank_four i
  change (row B (f.p i)).card = 4 at four
  change row B (f.p i) = row B (f.p j) at same
  simp only [hits, ← same, inter_self] at hit
  exact (by omega : False)

theorem MarkedLowFamily.twin {B : Blocks} {k d : ℕ} (f : MarkedLowFamily B k d)
    (i : Fin k) (hi : i.val < d) : ∃ q, q ≠ f.p i ∧ row B q = row B (f.p i) := by
  obtain ⟨_,x,y,ne,hx,hy⟩ := ElevenCore.mem_doubledTypes.mp ((f.doubled i).2 hi)
  by_cases e : x = f.p i
  · exact ⟨y, by simpa [e] using ne.symm,hy⟩
  · exact ⟨x,e,hx⟩

theorem MarkedLowFamily.singleton {B : Blocks} {k d : ℕ} (f : MarkedLowFamily B k d)
    (i : Fin k) (hi : d ≤ i.val) (y : Point) (eq : row B y = row B (f.p i)) :
    y = f.p i := by
  by_contra ne
  have mem : row B (f.p i) ∈ ElevenCore.doubledTypes B :=
    ElevenCore.mem_doubledTypes.mpr ⟨f.rank_four i,y,f.p i,ne,eq,rfl⟩
  have lt := (f.doubled i).1 mem
  omega

private noncomputable def MarkedLowFamily.snoc {B : Blocks} {k d : ℕ}
    (f : MarkedLowFamily B k d) (hd : d ≤ k) (x : Point) (rk : rank B x = 4)
    (single : row B x ∉ ElevenCore.doubledTypes B) (meet : ∀ i, hits B (f.p i) x = 1) :
    MarkedLowFamily B (k+1) d where
  p := Fin.snoc f.p x
  rank_four := by
    intro i
    induction i using Fin.lastCases <;> simp [rk,f.rank_four]
  linear := by
    intro i j ne
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (ne rfl).elim
    · simpa [hits,inter_comm] using meet _
    · simpa using meet _
    · simpa using f.linear _ _ (by simpa using ne)
  doubled := by
    intro i
    induction i using Fin.lastCases
    · simpa [single] using hd
    · simpa using f.doubled _

private theorem take_doubles {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {D : Finset (Finset Block)}
    (hd : D ⊆ ElevenCore.doubledTypes B) {k : ℕ} (hk : D.card = k) :
    ∃ f : MarkedLowFamily B k k, ∀ i, row B (f.p i) ∈ D := by
  let e : Fin k ≃ D := Fintype.equivOfCardEq (by simpa using hk.symm)
  have each (i : Fin k) := ElevenCore.mem_doubledTypes.mp (hd (e i).property)
  choose p q ne hp hq using fun i => (each i).2
  have rankP (i : Fin k) : rank B (p i) = 4 := by
    change (row B (p i)).card = 4
    rw [hp i]
    exact (each i).1
  refine ⟨⟨p,rankP,?_,?_⟩,fun i => hp i ▸ (e i).property⟩
  · intro i j ij
    apply doubled_rank_four_linear cap cov _ (q i) _ (q j) (rankP i) (rankP j)
      (ne i) (ne j) ((hq i).trans (hp i).symm) ((hq j).trans (hp j).symm)
    rw [hp i,hp j]
    exact fun eq => ij (e.injective (Subtype.ext eq))
  · intro i
    exact iff_of_true (hd (hp i ▸ (e i).property)) i.isLt

theorem five_marked_low_rows {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (many : 3 ≤ (ElevenCore.doubledTypes B).card) :
    Nonempty (MarkedLowFamily B 5 (min (ElevenCore.doubledTypes B).card 5)) := by
  classical
  let D := ElevenCore.doubledTypes B
  have cap (i : Block) := (full i).le
  change 3 ≤ D.card at many
  change Nonempty (MarkedLowFamily B 5 (min D.card 5))
  by_cases large : 5 ≤ D.card
  · obtain ⟨S,sub,size⟩ := exists_subset_card_eq (s := D) large
    obtain ⟨f,_⟩ := take_doubles cap cov sub size
    simpa [min_eq_right large] using (show Nonempty (MarkedLowFamily B 5 5) from ⟨f⟩)
  have lower := (population cap cov).1
  have clean := cleanAgainst_loss cap cov (show D ⊆ ElevenCore.doubledTypes B from Subset.rfl)
  let C := cleanAgainst B D
  change (low B).card ≤ C.card + 4 * D.card at clean
  have nonempty : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := nonempty
  have rx := (mem_filter.mp (mem_cleanAgainst.mp hx).1).2
  have sx := cleanAgainst_singleton hx
  rcases (show D.card = 3 ∨ D.card = 4 by omega) with d3 | d4
  · obtain ⟨f,mem⟩ := take_doubles cap cov (show D ⊆ ElevenCore.doubledTypes B from Subset.rfl) d3
    have hxmeet (i : Fin 3) : hits B (f.p i) x = 1 := (mem_cleanAgainst.mp hx).2 _ (mem i)
    obtain ⟨y,hy,xy⟩ := find_linear_partner cap cov (by omega) hx rx
    have cy := mem_of_mem_erase hy
    have ry := (mem_filter.mp (mem_cleanAgainst.mp cy).1).2
    have sy := cleanAgainst_singleton cy
    let f' := f.snoc (by decide) x rx sx hxmeet
    have hymeet (i : Fin 4) : hits B (f'.p i) y = 1 := by
      induction i using Fin.lastCases
      · change hits B (Fin.snoc (α := fun _ => Point) f.p x (Fin.last 3)) y = 1
        rw [Fin.snoc_last]
        exact xy
      · simpa [f',MarkedLowFamily.snoc,hits] using (mem_cleanAgainst.mp cy).2 _ (mem _)
    rw [d3]
    exact ⟨f'.snoc (by decide) y ry sy hymeet⟩
  · obtain ⟨f,mem⟩ := take_doubles cap cov (show D ⊆ ElevenCore.doubledTypes B from Subset.rfl) d4
    have hxmeet (i : Fin 4) : hits B (f.p i) x = 1 := (mem_cleanAgainst.mp hx).2 _ (mem i)
    rw [d4]
    exact ⟨f.snoc (by decide) x rx sx hxmeet⟩

#print axioms five_marked_low_rows

end CoverForty.Incidence
