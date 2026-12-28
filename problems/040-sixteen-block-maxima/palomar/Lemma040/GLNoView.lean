module

public import Lemma040.GLShared
public import Lemma040.GLDiag

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {T : Family} {w : Mask → Nat} {m h i j z b : Nat} {X Y R U : Mask}

theorem Fault.pair (f : Fault T X i R z) (d : View T w m h) : (tower T i).card = 2 := by
  have count : (∑ S ∈ tower T i, w S) = ∑ _ ∈ tower T i, 1 := by
    refine sum_congr rfl ?_
    intro S hs
    obtain ⟨s,p⟩ := mem_filter.mp hs
    obtain ⟨j,U,b,g⟩ := d.fault s (f.all_off d s p)
    exact (g.unit d).2
  rw [← card_eq_sum_ones,d.hub i f.hub] at count
  exact count.symm.trans (f.unit d).1

/-- Four distinct triples, but only three tag labels. -/
theorem impossible (d : View T w m h) : False := by
  obtain ⟨A,u,off⟩ := has_off d
  obtain ⟨i,R,z,f⟩ := d.fault u off
  obtain ⟨B,U,b,g⟩ := f.other d
  let F := tower T i ∪ tower T (opp i)
  have there : ∀ S ∈ F, S ∈ T ∧ cell S ∉ lines := by
    intro S hs
    rcases mem_union.mp hs with x | x
    · obtain ⟨s,p⟩ := mem_filter.mp x
      exact ⟨s,f.all_off d s p⟩
    obtain ⟨s,p⟩ := mem_filter.mp x
    exact ⟨s,g.all_off d s p⟩
  have sep : Disjoint (tower T i) (tower T (opp i)) := by
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨s,p⟩ := mem_filter.mp hs
    exact (hub_facts f.hub).2.2.2.1
      (d.one_hub s f.hub p g.hub (mem_filter.mp ht).2)
  have four : F.card = 4 := by
    rw [show F = tower T i ∪ tower T (opp i) from rfl,card_union_of_disjoint sep,
      f.pair d,g.pair d]
  have inc : F.image tag ⊆ powersetCard 1 tags := by
    intro L hl
    obtain ⟨S,s,rfl⟩ := mem_image.mp hl
    exact mem_powersetCard.mpr ⟨inter_subset_right,(d.tri S (there _ s).1).2.2⟩
  have lt : (F.image tag).card < F.card := by
    rw [four]
    exact lt_of_le_of_lt (card_le_card inc) (by decide)
  obtain ⟨X,x,Y,y,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt lt
  obtain ⟨j,V,c,p⟩ := d.fault (there _ x).1 (there _ x).2
  obtain ⟨l,W,t,q⟩ := d.fault (there _ y).1 (there _ y).2
  exact p.different q d ne eq

end Capacity16.Grid
