module

public import Lemma040.Frames
public import Lemma040.Turn
public import Lemma040.Invoice
public import Lemma040.Residual

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

variable {F : List Nat} {P : Family} {s : Frame} {q : Quote}

theorem price_end (root : Root F) (fit : Fits F s) (good : Eligible F P)
    (pos : Has F s P) (neg : Avoids s P) (stepFact : LocalFact F s (.pay q)) :
    Priced (fam F) P := by
  obtain ⟨xs,rest⟩ := residual root fit good pos neg
  obtain ⟨price,all⟩ := stepFact
  refine invoice root fit pos rest price (all xs rest.further) ?_
  intro S hS big
  exact (price.paid S (good.sub S hS)
    (fun a ha => good.pair S hS _ (pos a ha))
    (excludes_taken fit good neg hS big)).1 big

/-- A tested member of the bundle is in the actual remainder. No conclusion
about other members being present or absent is needed. -/
theorem price_bundle {J : List Nat} {y x : Nat}
    (root : Root F) (fit : Fits F s) (good : Eligible F P)
    (pos : Has F s P) (neg : Avoids s P)
    (checked : groupQuote F s J y q = true)
    (stepFact : LocalFact F s (.bundle J y q))
    (mem : x ∈ J) (live : cells x ∈ P) : Priced (fam F) P := by
  obtain ⟨xs,rest⟩ := residual root fit good pos neg
  obtain ⟨detail,price,all⟩ := stepFact
  have tests : ∀ a ∈ J, fourMask a = true ∧ fresh F s a = true := by
    have z := (unpackAnd (unpackAnd (unpackAnd checked).1).1).2
    simpa only [List.all_eq_true,Bool.and_eq_true] using z
  have new := (tests x mem).2
  have notUsed := newcomer root fit new
  have rem : cells x ∈ fam xs := by
    rw [rest.exactRows]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨in_fours.mpr
      ⟨live,(count_card x).symm.trans (detail.all_four x mem)⟩,notUsed.1⟩,notUsed.2⟩
  have actual : x ∈ xs := by
    obtain ⟨z,hz,eq⟩ := in_fam.mp rem
    have := same_code (rest.further.entries z hz).1 (fresh_info new).1 eq
    exact this ▸ hz
  refine invoice root fit pos rest price (all xs rest.further ⟨x,actual,mem⟩) ?_
  intro S hS big
  exact detail.large S (good.sub S hS) big
    (fun a ha => good.pair S hS _ (pos a ha))
    ⟨x,mem,good.pair S hS _ live⟩ (excludes_taken fit good neg hS big)

theorem send_mono (e : Equiv.Perm Nat) {A B : Family} (sub : A ⊆ B) :
    send e A ⊆ send e B := image_mono (fun S => S.image e) sub

theorem pattern_end {k : Kind} {p : List Nat} {allow : Kind → Prop}
    (root : Root F) (fit : Fits F s) (good : Eligible F P)
    (pos : Has F s P) (neg : Avoids s P) (perm : validPerm p = true)
    (stepFact : LocalFact F s (.exit k p)) (yes : allow k) : Pattern allow P := by
  obtain ⟨xs,rest⟩ := residual root fit good pos neg
  obtain ⟨_,cp,noMore⟩ := stepFact
  obtain ⟨e,fixed,_,copiesAll⟩ := turn perm
  have eq := copiesAll _ _ cp
  have part := top_mem fit good pos
  refine ⟨k,e,yes,fixed,eq ▸ send_mono e part,?_⟩
  intro full
  have hn := rest.exactRows
  rw [noMore full xs rest.further] at hn
  have whole : fam (F ++ s.fours) = fours P := by
    apply Subset.antisymm part
    intro S hs
    rw [fam_append,mem_union]
    by_contra h
    have absent : S ∈ (fours P \ fam F) \ fam s.fours :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs,fun he => h (Or.inl he)⟩,fun he => h (Or.inr he)⟩
    rw [← hn] at absent
    simp [fam] at absent
  rw [← whole]
  exact eq

end Heavy.Global
