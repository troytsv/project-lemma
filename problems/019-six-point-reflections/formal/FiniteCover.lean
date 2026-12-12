import ResidueScan
import Transfer

namespace Scan019
open Prime019 Finset Packed019 Transfer019

variable {p : ℕ} [Fact p.Prime] {pool : Pool}

theorem score_le (p : ℕ) : Reps019.score p ≤ 26 := by
  unfold Reps019.score
  split <;> decide

theorem five_sound {xs : List ℕ} {key : ℕ}
    (h : five p pool xs key = true) (hb : ∀ x ∈ xs, x < p) (hl : xs.length = 5)
    (hc : (pointSet p xs).card = 5) (hf : ProgressionFree (pointSet p xs))
    (hs : (reflections (pointSet p xs)).card ≤ 21) :
    maps p (pool.map Prod.fst) xs key = true := by
  have hm : pointSet p xs = xs.toFinset.image (fun x : ℕ => (x : ZMod p)) := by
    ext x
    simp [pointSet]
  have ha : xs.toFinset.card = 5 := by
    have h1 := List.toFinset_card_le (l := xs)
    rw [hm] at hc
    have h2 := card_image_le (s := xs.toFinset) (f := fun x : ℕ => (x : ZMod p))
    omega
  have hv : (values p xs).toFinset.card ≤ 21 := by rwa [count_reflections hb] at hs
  have hpack := (Nat.mod_le (values p xs).toFinset.card 63).trans hv
  simpa [five,pack_mod,ha,not_badAP hb hf,show ¬21 < (values p xs).toFinset.card % 63 from
    Nat.not_lt.mpr hpack] using h

def Covered (p : ℕ) [Fact p.Prime] (pool : Pool) (A : Finset (ZMod p)) : Prop :=
  ∃ xs key, maps p (pool.map Prod.fst) xs key = true ∧ HasAffineShape A (pointSet p xs)

/-- Every qualifying base has a certified label in the pool, using the physical two-chart theorem. -/
theorem chart_cover (hp : 27 < p) {words : List (ℕ × ℕ)} (h : both p pool words = true)
    {B : Finset (ZMod p)} (hc : B.card = 5) (hf : ProgressionFree B)
    (hs : (reflections B).card ≤ 21) : Covered p pool B := by
  obtain ⟨t,d,hd,x,y,hxy⟩ := PhysicalJoin.five_normalized hp hc hf hs
  have choose (first : Bool) (hchart : B.image (affine t d) =
      pointSet p (chart p first x.val y.val)) : Covered p pool B := by
    have hchecks := List.all_eq_true.mp (List.all_eq_true.mp h x.val (List.mem_range.mpr x.val_lt))
      y.val (List.mem_range.mpr y.val_lt)
    let xs := chart p first x.val y.val
    have test : ∃ key, five p pool xs key = true := by
      cases first
      · exact ⟨_,(Bool.and_eq_true_iff.mp hchecks).2⟩
      · exact ⟨_,(Bool.and_eq_true_iff.mp hchecks).1⟩
    obtain ⟨key,hk⟩ := test
    have hb : ∀ a ∈ xs, a < p := by
      have hx := x.val_lt
      have hy := y.val_lt
      have hxp := Nat.mod_lt (x.val+2) (by omega : 0 < p)
      cases first <;> simp [xs,chart] <;> omega
    have ha : HasAffineShape (pointSet p xs) B := ⟨t,d,hd,hchart.symm⟩
    obtain ⟨he,hfree,hscore⟩ := shape_data ha hf
    exact ⟨xs,key,five_sound hk hb (by cases first <;> rfl) (he.trans hc) hfree (hscore.le.trans hs),
      shape_symm ha⟩
  rcases hxy with h1|h2
  · apply choose true
    rw [h1.1]
    simp [chart,pointSet]
  · apply choose false
    rw [h2.1]
    simp [chart,pointSet,ZMod.natCast_mod]

theorem catalogue_cover (hp : 81 < p) {keys : List ℕ} (h : catalogue p pool keys = true)
    {B : Finset (ZMod p)} (hc : B.card = 5) (hf : ProgressionFree B)
    (hs : (reflections B).card ≤ 21) : Covered p pool B := by
  obtain ⟨b,hb,hshape⟩ := (IntegerLift.catalogue_iff hp B).mp ⟨hc,hf,hs⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
  have test := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi,he] at test
  have bounds := (Reflection019.fiveCatalogue_member_spec hb).2.2.2.2.2.2.2
  have heq : pointSet p (b.map Int.toNat) = reduce p b.toFinset := by
    ext z
    simp only [mem_pointSet, List.mem_map, reduce, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨n,hn,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (bounds n (List.mem_toFinset.mpr hn)).1]⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n.toNat,⟨n,hn,rfl⟩,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (bounds n (List.mem_toFinset.mpr hn)).1]⟩
  refine ⟨b.map Int.toNat,_,test,?_⟩
  rw [heq]
  exact hshape

#print axioms chart_cover
#print axioms catalogue_cover
end Scan019
