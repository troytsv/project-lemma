module

public import FivePoint004.Basics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SparseCritical

variable {p : ℕ}

def ordinarySum (A B : Finset (ZMod p)) := B.biUnion fun b => A.image fun a => a+b
def restrictedSum (A B : Finset (ZMod p)) := B.biUnion fun b => (A.erase b).image fun a => a+b

/-- The diagonal-defect argument of Li–Long–Liang, §4, at arbitrary cardinality. -/
theorem top_structure [Fact p.Prime] (A B : Finset (ZMod p)) (hl : 5 ≤ B.card)
    (hc : (restrictedSum A B).card = A.card + B.card - 2)
    (hr : A.card + 2*B.card ≤ p+1) (ht : (ordinarySum A B).card = p-1) :
    APFree B ∧ (fullReflections B).card < 3*B.card := by
  let D := ordinarySum A B \ restrictedSum A B
  let C := (A ∩ B).image fun b => b+b
  have hs : restrictedSum A B ⊆ ordinarySum A B := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨a,(Finset.mem_erase.mp ha).2,rfl⟩⟩
  have hd : D ⊆ C := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    by_cases hab : a=b
    · subst a
      exact Finset.mem_image.mpr ⟨b,Finset.mem_inter.mpr ⟨ha,hb⟩,rfl⟩
    · exact False.elim (h2 (Finset.mem_biUnion.mpr ⟨b,hb,
        Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hab,ha⟩,rfl⟩⟩))
  have hcount : D.card = p-1-(A.card+B.card-2) := by
    change (ordinarySum A B \ restrictedSum A B).card = _
    rw [Finset.card_sdiff_of_subset hs,ht,hc]
  have hdC := Finset.card_le_card hd
  have hCi : C.card ≤ (A∩B).card := Finset.card_image_le
  have hiB : A∩B ⊆ B := Finset.inter_subset_right
  have hiC := Finset.card_le_card hiB
  have heq := Finset.eq_of_subset_of_card_le hd (by omega)
  have hAB := Finset.eq_of_subset_of_card_le hiB (by omega)
  have hBA : B ⊆ A := by
    intro x hx
    exact (Finset.mem_inter.mp (hAB.symm ▸ hx : x∈ A∩B)).1
  have avoid (b c : ZMod p) (hb : b∈B) (hcb : c∈B) (hne : c≠b) :
      b+b-c ∉ A := by
    intro hx
    have hDiag : b+b ∈ D := by
      rw [heq, show C = (A∩B).image (fun b => b+b) from rfl,hAB]
      exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    have hnc : b+b-c ≠ c := by
      intro h
      have hh : 2*(b-c)=0 := by linear_combination h
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left htwo)).symm
    exact (Finset.mem_sdiff.mp hDiag).2 (Finset.mem_biUnion.mpr ⟨c,hcb,Finset.mem_image.mpr
      ⟨b+b-c,Finset.mem_erase.mpr ⟨hnc,hx⟩,sub_add_cancel _ _⟩⟩)
  constructor
  · intro a ha b hb c hcb he
    by_contra hne
    have hc' : b+b-a=c := by rw [← he]; abel
    exact avoid b a hb ha hne (hc' ▸ hBA hcb)
  · have contain : fullReflections B ⊆ B ∪ Aᶜ := by
      intro z hz
      obtain ⟨b,hb,ht'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨c,hcb,rfl⟩ := Finset.mem_image.mp ht'
      by_cases hne : c=b
      · subst c
        exact Finset.mem_union_left _ (by simpa using hb)
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (avoid b c hb hcb hne))
    have hbound := (Finset.card_le_card contain).trans (Finset.card_union_le B Aᶜ)
    rw [Finset.card_compl,ZMod.card] at hbound
    omega

end SparseCritical
