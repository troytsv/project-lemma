import FiniteCover
import ExtendSound

namespace Scan019
open Prime019 Transfer019 Finset
variable {p : ℕ} [Fact p.Prime]

/-- A verified row covers the entire affine class of its base, including arbitrary sixth points. -/
theorem complete (hp : 29 ≤ p) (checked : Checked p) {A : Finset (ZMod p)}
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ Reps019.score p) :
    ∃ ys ∈ Reps019.reps p, HasAffineShape A (pointSet p ys) := by
  obtain ⟨pool,small,large,hvalid⟩ := checked
  have hpass := Bool.and_eq_true_iff.mp hvalid
  obtain ⟨x,hx,hdel⟩ := Modular019.physical_deletion A hc hf (hs.trans (score_le p))
  have h5 : (A.erase x).card = 5 := by rw [card_erase_of_mem hx,hc]
  have hfree := Modular019.progressionFree_mono (erase_subset x A) hf
  have hcvr : Covered p pool (A.erase x) := by
    have h := hpass.2
    split at h
    · exact chart_cover (by omega) h h5 hfree hdel
    · exact catalogue_cover (by omega) h h5 hfree hdel
  obtain ⟨xs,k,hm,ha⟩ := hcvr
  obtain ⟨ys,hys,hmap⟩ := maps_sound hm
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hys
  have hextend := List.all_eq_true.mp hpass.1 row hr
  obtain ⟨t,d,hd,he⟩ := shape_symm (shape_trans ha hmap)
  have hiz : affine t d x ∉ pointSet p row.1 := by
    rw [he]
    intro h
    obtain ⟨b,hb,heb⟩ := mem_image.mp h
    exact (mem_erase.mp hb).1 (affine_inj t hd heb)
  have hclass : HasAffineShape (insert (affine t d x) (pointSet p row.1)) A := by
    refine ⟨t,d,hd,?_⟩
    rw [he,← image_insert,insert_erase hx]
  obtain ⟨_,hF,hS⟩ := shape_data hclass hf
  obtain ⟨zs,hz,hshape⟩ := extend_sound hextend hiz hF (hS.le.trans hs)
  exact ⟨zs,hz,shape_trans (shape_symm hclass) hshape⟩

#print axioms complete
end Scan019
