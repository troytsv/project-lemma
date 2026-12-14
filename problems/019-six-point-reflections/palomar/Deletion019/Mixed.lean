module

public import Deletion019.PathTypes

@[expose] public section

namespace Score27Path
open Finset

variable {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]

private theorem overlap_form {A : Finset K} {o q f a b : K}
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hA : A.card = 6)
    (ho : o ∈ A) (hq : q ∈ A) (hf : f ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (hoq : o ≠ q) (hof : o ≠ f) (hab : a ≠ b)
    (hao : a ≠ o) (haq : a ≠ q) (haf : a ≠ f)
    (hbo : b ≠ o) (hbq : b ≠ q) (hbf : b ≠ f)
    (hcentral : b - a = 2 * (q - o) ∨ a - b = 2 * (q - o))
    (hlong : f - o = 4 * (q - o) ∨ f - o = -(4 * (q - o))) :
    FormD A ∨ FormE A := by
  let t := q - o
  have ht : t ≠ 0 := sub_ne_zero.mpr hoq.symm
  have hqf : q ≠ f := by
    intro h
    rcases hlong with hpos | hneg
    · rw [← h] at hpos
      have hz : (3 : K) * t = 0 := by
        dsimp [t]
        linear_combination -hpos
      exact ht ((mul_eq_zero.mp hz).resolve_left h3)
    · rw [← h] at hneg
      have hz : (5 : K) * t = 0 := by
        dsimp [t]
        linear_combination hneg
      exact ht ((mul_eq_zero.mp hz).resolve_left h5)
  let B : Finset K := [o, q, f, a, b].toFinset
  have hsub : B ⊆ A := by
    intro z hz
    change z ∈ ([o, q, f, a, b] : List K).toFinset at hz
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hnodup : ([o, q, f, a, b] : List K).Nodup := by
    simp [hoq, hof, hqf, hao.symm, haq.symm, haf.symm, hbo.symm, hbq.symm, hbf.symm, hab]
  have hsize : B.card + 1 = A.card := by
    have hB : B.card = 5 := List.toFinset_card_of_nodup hnodup
    exact (congrArg (· + 1) hB).trans hA.symm
  obtain ⟨w, _, hw⟩ := exists_eq_insert_iff.mpr ⟨hsub, hsize⟩
  have he : A = {o, q, f, a, b, w} := by
    rw [← hw]
    ext z
    simp only [B, mem_insert, mem_singleton, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, false_or, or_comm, or_left_comm]
  have hqt : o + t = q := by dsimp [t]; ring
  have mk (x z : K) (hz : z - x = 2 * t) (hes : A = {o, q, f, x, z, w}) :
      FormD A ∨ FormE A := by
    have hzt : x + 2 * t = z := by linear_combination -hz
    rcases hlong with hpos | hneg
    · have hft : o + 4 * t = f := by dsimp [t]; linear_combination -hpos
      exact Or.inl ⟨o, t, x, w, ht, by rwa [hqt, hft, hzt]⟩
    · have hft : o - 4 * t = f := by dsimp [t]; linear_combination -hneg
      exact Or.inr ⟨o, t, x, w, ht, by rwa [hqt, hft, hzt]⟩
  rcases hcentral with hcentral | hcentral
  · exact mk a b hcentral he
  · exact mk b a hcentral (by simpa only [insert_comm a b] using he)

theorem mixed {A : Finset K} {r s a b c d u v : K}
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hA : A.card = 6)
    (h : Match A false r a b c d) (h' : Match A true s a b u v) :
    FormC A ∨ FormD A ∨ FormE A := by
  have he := h.eqs
  have he' := h'.eqs
  change 2 * c - a = r ∧ 2 * d - b = r at he
  change 2 * a - u = s ∧ 2 * b - v = s at he'
  have hs : b - a = 2 * (d - c) := by linear_combination he.1 - he.2
  have hl : v - u = 2 * (b - a) := by linear_combination he'.1 - he'.2
  have hfour : v - u = 4 * (d - c) := by linear_combination hl + 2 * hs
  by_cases hcu : c = u
  · exact Or.inr (overlap_form h3 h5 hA h.hc h.hd h'.hd h.ha h.hb h.cd
      (by simpa only [← hcu] using h'.cd) h.ab h.ac h.ad h'.ad h.bc h.bd h'.bd
      (.inl hs) (.inl (by simpa only [← hcu] using hfour)))
  by_cases hcv : c = v
  · have hlast : u - c = -(4 * (d - c)) := by
      rw [← hcv] at hfour
      linear_combination -hfour
    exact Or.inr (overlap_form h3 h5 hA h.hc h.hd h'.hc h.ha h.hb h.cd
      (by simpa only [← hcv] using h'.cd.symm) h.ab h.ac h.ad h'.ac h.bc h.bd h'.bc
      (.inl hs) (.inr hlast))
  have hrev : a - b = 2 * (c - d) := by linear_combination -hs
  by_cases hdu : d = u
  · have hlast : v - d = -(4 * (c - d)) := by
      rw [← hdu] at hfour
      linear_combination hfour
    exact Or.inr (overlap_form h3 h5 hA h.hd h.hc h'.hd h.ha h.hb h.cd.symm
      (by simpa only [← hdu] using h'.cd) h.ab h.ad h.ac h'.ad h.bd h.bc h'.bd
      (.inr hrev) (.inr hlast))
  by_cases hdv : d = v
  · have hlast : u - d = 4 * (c - d) := by
      rw [← hdv] at hfour
      linear_combination -hfour
    exact Or.inr (overlap_form h3 h5 hA h.hd h.hc h'.hc h.ha h.hb h.cd.symm
      (by simpa only [← hdv] using h'.cd.symm) h.ab h.ad h.ac h'.ac h.bd h.bc h'.bc
      (.inr hrev) (.inl hlast))
  let B : Finset K := [c, d, a, b, u, v].toFinset
  have hsub : B ⊆ A := by
    intro z hz
    change z ∈ ([c, d, a, b, u, v] : List K).toFinset at hz
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h.hc, h.hd, h.ha, h.hb, h'.hc, h'.hd]
  have hnodup : ([c, d, a, b, u, v] : List K).Nodup := by
    simp [h.cd, h.ac.symm, h.bc.symm, hcu, hcv, h.ad.symm, h.bd.symm, hdu, hdv,
      h.ab, h'.ac, h'.ad, h'.bc, h'.bd, h'.cd]
  have hBcard : B.card = 6 := List.toFinset_card_of_nodup hnodup
  have heq : A = B := (eq_of_subset_of_card_le hsub (hA.trans hBcard.symm).le).symm
  refine Or.inl ⟨c, d - c, a, u, sub_ne_zero.mpr h.cd.symm, ?_⟩
  have hdt : c + (d - c) = d := by ring
  have hbt : a + 2 * (d - c) = b := by linear_combination -hs
  have hvt : u + 4 * (d - c) = v := by linear_combination -hfour
  simpa [B, hdt, hbt, hvt] using heq

#print axioms mixed

end Score27Path
