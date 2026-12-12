import CatalogueResult
import FiveStatistics

namespace SixthCross

private theorem bins {α : Type*} (w : α → ℕ) (xs : List α) :
    (xs.filter (fun x => w x = 19)).length + (xs.filter (fun x => w x = 20)).length +
    (xs.filter (fun x => w x = 21)).length + (xs.filter (fun x => w x < 19)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons]
    simp only [decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- Extract the minimum from the released counts without rechecking catalogue entries. -/
theorem catalogue_floor {b : List ℤ} (hb : b ∈ Reflection019.fiveCatalogue) :
    19 ≤ (Reflection019.reflections b.toFinset).card := by
  let w (x : List ℤ) := (Reflection019.reflections x.toFinset).card
  have cnt := bins w Reflection019.fiveCatalogue
  obtain ⟨a,c,d⟩ := Reflection019.fiveCatalogue_count_by_reflections
  have len := Reflection019.fiveCatalogue_length_nodup.1
  change _ + _ + _ + _ ≤ _ at cnt
  dsimp only [w] at cnt
  rw [a,c,d,len] at cnt
  by_contra! h
  have hm : b ∈ Reflection019.fiveCatalogue.filter (fun x => (Reflection019.reflections x.toFinset).card < 19) :=
    List.mem_filter.mpr ⟨hb, by simpa using h⟩
  have hpos := List.length_pos_of_mem hm
  omega

theorem physical_floor {p : ℕ} [Fact p.Prime] (hp : 81 < p) (B : Finset (ZMod p))
    (hc : B.card = 5) (hf : Prime019.ProgressionFree B) (hs : (Prime019.reflections B).card ≤ 21) :
    19 ≤ (Prime019.reflections B).card := by
  obtain ⟨b,hb,t,d,hd,hB⟩ := (IntegerLift.catalogue_iff hp B).mp ⟨hc,hf,hs⟩
  have bounds := (Reflection019.fiveCatalogue_member_spec hb).2.2.2.2.2.2.2
  have h27 : ∀ z ∈ b.toFinset, 0 ≤ z ∧ z ≤ 27 :=
    fun z hz => ⟨(bounds z hz).1, (bounds z hz).2.trans (by decide)⟩
  change B = (b.toFinset.image (fun n : ℤ => (n : ZMod p))).image (Prime019.affine t d) at hB
  rw [hB,Prime019.reflections_image,Finset.card_image_of_injective _ (Prime019.affine_inj t hd)]
  change 19 ≤ (Modular019.reflections _).card
  rw [NoWrap.reflection_eq hp h27]
  exact catalogue_floor hb

#print axioms physical_floor
end SixthCross
