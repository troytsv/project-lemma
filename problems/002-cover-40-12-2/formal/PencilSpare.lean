import Incidence

namespace CoverForty.PencilSpare

variable {α : Type*} [DecidableEq α]

/-- The exterior cover associated to a center and its unique spare block. -/
structure ExteriorCover (X P Q S : Finset α) : Prop where
  petalLeft : P ⊆ X
  petalRight : Q ⊆ X
  leftCap : P.card ≤ 9
  rightCap : Q.card ≤ 9
  covers : X ⊆ (P ∪ Q) ∪ S

structure TightExterior (X P Q S : Finset α) : Prop where
  leftCard : P.card = 9
  rightCard : Q.card = 9
  spareCard : S.card = 10
  petalsDisjoint : Disjoint P Q
  leftDisjoint : Disjoint P S
  rightDisjoint : Disjoint Q S
  partition : (P ∪ Q) ∪ S = X

private theorem spare_lower {X P Q S : Finset α}
    (hx : X.card = 28) (h : ExteriorCover X P Q S) : 10 ≤ S.card := by
  have hcover := Finset.card_le_card h.covers
  have hpq := Finset.card_union_le P Q
  have hall := Finset.card_union_le (P ∪ Q) S
  have hl := h.leftCap
  have hr := h.rightCap
  omega

theorem tight_exterior {X P Q S : Finset α} (hx : X.card = 28)
    (h : ExteriorCover X P Q S) (hs : S ⊆ X) (hcap : S.card ≤ 10) :
    TightExterior X P Q S := by
  have heq := Finset.Subset.antisymm
    (Finset.union_subset (Finset.union_subset h.petalLeft h.petalRight) hs) h.covers
  have hpq := Finset.card_union_add_card_inter P Q
  have hall := Finset.card_union_add_card_inter (P ∪ Q) S
  rw [heq, hx] at hall
  have hl := h.leftCap
  have hr := h.rightCap
  have hp : (P ∩ Q).card = 0 := by omega
  have hps : ((P ∪ Q) ∩ S).card = 0 := by omega
  have hd : Disjoint (P ∪ Q) S :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hps)
  exact ⟨by omega, by omega, by omega,
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hp),
    hd.mono_left Finset.subset_union_left, hd.mono_left Finset.subset_union_right, heq⟩

structure SplitSpare (C X A D : Finset α) (P Q : α → Finset α) : Prop where
  leftCard : (A ∩ C).card = 2
  rightCard : (D ∩ C).card = 2
  centersDisjoint : Disjoint (A ∩ C) (D ∩ C)
  leftExterior : ∀ c ∈ A ∩ C, TightExterior X (P c) (Q c) (A ∩ X)
  rightExterior : ∀ c ∈ D ∩ C, TightExterior X (P c) (Q c) (D ∩ X)

theorem spare_dichotomy {C X A D : Finset α} {P Q : α → Finset α}
    (hc : C.card = 4) (hx : X.card = 28) (hsep : Disjoint C X)
    (ha : A.card ≤ 12) (hd : D.card ≤ 12) (hcenter : C ⊆ A ∪ D)
    (hleft : ∀ c ∈ C, c ∈ A → c ∉ D → ExteriorCover X (P c) (Q c) (A ∩ X))
    (hright : ∀ c ∈ C, c ∈ D → c ∉ A → ExteriorCover X (P c) (Q c) (D ∩ X)) :
    C ⊆ A ∩ D ∨ SplitSpare C X A D P Q := by
  have capacity (S : Finset α) (hS : S.card ≤ 12) :
      (S ∩ C).card + (S ∩ X).card ≤ 12 := by
    have hdis : Disjoint (S ∩ C) (S ∩ X) :=
      hsep.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdis]
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans hS
  have hca := capacity A ha
  have hcd := capacity D hd
  have outside (S : Finset α) (hS : (S ∩ C).card ≤ 2) :
      ∃ c ∈ C, c ∉ S := by
    by_contra! hn
    have hsub : C ⊆ S ∩ C := fun c hmem => Finset.mem_inter.mpr ⟨hn c hmem, hmem⟩
    have hle := Finset.card_le_card hsub
    omega
  have hlcap (c : α) (cm : c ∈ C) (ca : c ∈ A) (cd : c ∉ D) : (A ∩ C).card ≤ 2 := by
    have := spare_lower hx (hleft c cm ca cd)
    omega
  have hrcap (c : α) (cm : c ∈ C) (cd : c ∈ D) (ca : c ∉ A) : (D ∩ C).card ≤ 2 := by
    have := spare_lower hx (hright c cm cd ca)
    omega
  have split (hla : (A ∩ C).card ≤ 2) (hrd : (D ∩ C).card ≤ 2) :
      SplitSpare C X A D P Q := by
    have hunion : (A ∩ C) ∪ (D ∩ C) = C := by
      ext c
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases Finset.mem_union.mp (hcenter h) with ha' | hd'
        · exact Or.inl ⟨ha', h⟩
        · exact Or.inr ⟨hd', h⟩
    have hcount := Finset.card_union_add_card_inter (A ∩ C) (D ∩ C)
    rw [hunion, hc] at hcount
    have hinter : ((A ∩ C) ∩ (D ∩ C)).card = 0 := by omega
    have hdis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
    refine ⟨by omega, by omega, hdis, ?_, ?_⟩
    · intro c cm
      obtain ⟨ca, cc⟩ := Finset.mem_inter.mp cm
      have cn : c ∉ D := fun cd => Finset.disjoint_left.mp hdis cm
        (Finset.mem_inter.mpr ⟨cd, cc⟩)
      exact tight_exterior hx (hleft c cc ca cn) Finset.inter_subset_right (by omega)
    · intro c cm
      obtain ⟨cd, cc⟩ := Finset.mem_inter.mp cm
      have cn : c ∉ A := fun ca => Finset.disjoint_left.mp hdis
        (Finset.mem_inter.mpr ⟨ca, cc⟩) cm
      exact tight_exterior hx (hright c cc cd cn) Finset.inter_subset_right (by omega)
  by_cases hb : C ⊆ A ∩ D
  · exact Or.inl hb
  right
  change ¬ (∀ c ∈ C, c ∈ A ∩ D) at hb
  push Not at hb
  obtain ⟨c, cc, hbad⟩ := hb
  rcases Finset.mem_union.mp (hcenter cc) with ca | cd
  · have hla := hlcap c cc ca (fun cd => hbad (Finset.mem_inter.mpr ⟨ca, cd⟩))
    obtain ⟨z, zc, za⟩ := outside A hla
    exact split hla (hrcap z zc ((Finset.mem_union.mp (hcenter zc)).resolve_left za) za)
  · have hrd := hrcap c cc cd (fun ca => hbad (Finset.mem_inter.mpr ⟨ca, cd⟩))
    obtain ⟨z, zc, zd⟩ := outside D hrd
    exact split (hlcap z zc ((Finset.mem_union.mp (hcenter zc)).resolve_right zd) zd) hrd


end CoverForty.PencilSpare
