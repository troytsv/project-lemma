module

public import Lemma040.PLBill
public import Lemma040.PJStep

@[expose] public section

namespace Prefix16
open Heavy16 Finset Cov Cov.PreJoin
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {A : List Nat} {e : Equiv.Perm Nat} {F : Family} {S : Mask}

/-- Encode the missing mask on the already chosen coordinates. No test on
    the order of the old rows, and no implication from label order to row order. -/
theorem add_mask (he : fixes e) (hs : S ∈ F) (sub : S ⊆ range 16) (four : S.card = 4)
    (hit : ∀ T ∈ F, (S ∩ T).Nonempty) (row : send e (F.erase S) = fam A) :
    ∃ a, cells a = S.image e ∧ Good A a ∧ send e F = fam (a :: A) := by
  have fits : S.image e ⊆ range 16 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact inside he j (sub hj)
  obtain ⟨a,lo,code⟩ := represent _ fits
  have fresh : a ∉ A := by
    intro ha
    have seen := read_mem row ha
    rw [recover code] at seen
    exact (mem_erase.mp seen).1 rfl
  have good : Good A a := by
    refine ⟨⟨lo,?_⟩,fresh,?_⟩
    · rw [count_cells,code,card_image_of_injective _ e.injective,four]
    intro b hb
    have m : cells b ∈ send e (F.erase S) := by rw [row]; exact member.mpr ⟨b,hb,rfl⟩
    obtain ⟨T,hT,eq⟩ := mem_image.mp m
    obtain ⟨i,hi⟩ := hit T (mem_erase.mp hT).2
    have left : e i ∈ cells a := code.symm ▸ mem_image_of_mem e (mem_inter.mp hi).1
    have right : e i ∈ cells b := eq ▸ mem_image_of_mem e (mem_inter.mp hi).2
    exact ⟨e i,(mem_cells.mp left).1,(mem_cells.mp left).2,(mem_cells.mp right).2⟩
  refine ⟨a,code,good,?_⟩
  have insert_row : send e F = insert (S.image e) (send e (F.erase S)) := by
    unfold send
    rw [← image_insert,insert_erase hs]
  rw [insert_row,row,← code]
  simp only [fam,List.map_cons,List.toFinset_cons]

/-- A single paid step in the physical coordinates. The packed multiplier
    list in the rejected branch belongs to the new entry followed by A. -/
theorem advance {v : Weight} {cuts : List Nat} {goals : List (List Nat)}
    (stage : Stage F v) (hs : S ∈ F) (least : ∀ T ∈ F, v S ≤ v T)
    (he : fixes e) (row : send e (F.erase S) = fam A)
    (valid : Rows A) (step : Paid A cuts goals) :
    ∃ B ∈ goals, ∃ f : Equiv.Perm Nat, fixes f ∧ send f F = fam B := by
  obtain ⟨a,_,good,full⟩ := add_mask he hs (stage.sub _ hs) (stage.four _ hs) (stage.meet _ hs) row
  rcases step.transfer good with ⟨w,_,_,bill⟩ | ⟨B,hB,ren⟩
  · have ok : Rows (a :: A) := by
      refine ⟨List.nodup_cons.mpr ⟨good.2.1,valid.1⟩,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact good.1.1
      · exact valid.2 _ hb
    exact (stage.no_bill hs least full (distinct ok) _ _ bill).elim
  · obtain ⟨g,hg,moved⟩ := turn ren
    exact ⟨B,hB,e.trans g,after he hg,by rw [send_twice,full,moved]⟩

end Prefix16
