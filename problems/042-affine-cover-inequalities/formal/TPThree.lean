import GCDefs
import PriceIndexed

namespace CriticalJoin.Greedy
open Finset Restrict RealPrice
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ} {U : Finset α}

theorem Traces.three_price (h : Traces I F W x U) (c3 : U.card = 3)
    (nt : ∀ i ∈ active I F U, (F i ∩ U).card ≤ 2) :
    111/4 ≤ cost (active I F U) (orig F W) x := by
  obtain ⟨a,b,c,ab,ac,bc,hu⟩ := card_eq_three.mp c3
  have ha : a ∈ U := by simp [hu]
  have hb : b ∈ U := by simp [hu]
  have hc : c ∈ U := by simp [hu]
  have labels (t : α) (ht : t ∈ U) : t = a ∨ t = b ∨ t = c := by
    simpa only [hu, mem_insert, mem_singleton] using ht
  have convertLoad (J : Finset ι) (t : α) :
      (∑ i ∈ J, if decide (t ∈ F i) then x i else 0) =
        ∑ i ∈ J, if t ∈ F i then x i else 0 := by
    simp only [decide_eq_true_eq]
  have load (t : α) (ht : t ∈ U) :=
    (convertLoad (active I F U) t).trans (h.2.2.2.1 t ht)
  refine RealPrice.indexed (S := active I F U) (s := orig F W) (x := x)
    (fun i => decide (a ∈ F i)) (fun i => decide (b ∈ F i)) (fun i => decide (c ∈ F i))
    ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨vi,lo,le,_⟩ := h.2.2.2.2.2 i hi
    refine ⟨vi, ?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (F i ∩ U).card from lo)
      obtain ⟨htf,htu⟩ := mem_inter.mp ht
      rcases labels t htu with rfl | rfl | rfl
      · exact Or.inl htf
      · exact Or.inr (Or.inl htf)
      · exact Or.inr (Or.inr htf)
    · simp only [decide_eq_true_eq]
      rintro ⟨pa,pb,pc⟩
      have sub : U ⊆ F i ∩ U := by
        intro t ht
        refine mem_inter.mpr ⟨?_,ht⟩
        rcases labels t ht with rfl | rfl | rfl
        · exact pa
        · exact pb
        · exact pc
      have bad := (card_le_card sub).trans (nt i hi)
      omega
    · intro pair
      simp only [decide_eq_true_eq] at pair
      refine le_trans ?_ le
      apply Finset.one_lt_card.mpr
      rcases pair with ⟨pa,pb⟩ | ⟨pa,pc⟩ | ⟨pb,pc⟩
      · exact ⟨a,mem_inter.mpr ⟨pa,ha⟩,b,mem_inter.mpr ⟨pb,hb⟩,ab⟩
      · exact ⟨a,mem_inter.mpr ⟨pa,ha⟩,c,mem_inter.mpr ⟨pc,hc⟩,ac⟩
      · exact ⟨b,mem_inter.mpr ⟨pb,hb⟩,c,mem_inter.mpr ⟨pc,hc⟩,bc⟩
  · exact load a ha
  · exact load b hb
  · exact load c hc

end CriticalJoin.Greedy
