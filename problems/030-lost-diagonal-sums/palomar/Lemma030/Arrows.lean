module

public import Lemma030.Reflection

@[expose] public section

/-!
At a point of B at most one edge of length d or 2d can depart, and at
most one can arrive. When both occur their lengths differ, giving an
edge of length 3d from the predecessor to the successor.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G} {d : G}

def tails (B : Finset G) (d : G) := {a ∈ B | a + d ∈ B}

lemma tail_sub (B : Finset G) (d : G) : tails B d ⊆ B := filter_subset _ _

omit [DecidableEq G] in
lemma no_both (h : Free B) (hd : d ≠ 0) {a : G} (ha : a ∈ B)
    (hm : a + -d ∈ B) (hp : a + d ∈ B) : False := by
  have he := h _ hm _ ha _ hp (by abel)
  exact hd (by simpa using he)

lemma half (h : Free B) (hd : d ≠ 0) : 2 * r B d ≤ B.card := by
  have hj : Disjoint (tails B d) (tails B (-d)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact no_both h hd ha (mem_filter.mp hb).2 hp
  have hc := card_le_card (union_subset (tail_sub B d) (tail_sub B (-d)))
  rw [card_union_of_disjoint hj] at hc
  change r B d + r B (-d) ≤ B.card at hc
  rwa [r_neg, ← two_mul] at hc

private def depart (B : Finset G) (d : G) := tails B d ∪ tails B (d+d)

private lemma depart_card (h : Free B) (hd : d ≠ 0) :
    (depart B d).card = r B d + r B (d+d) := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  have he := h _ ha _ hp _ (mem_filter.mp hb).2 (by abel)
  exact hd (by simpa using he.symm)

private lemma depart_sub (B : Finset G) (d : G) : depart B d ⊆ B :=
  union_subset (tail_sub B _) (tail_sub B _)

private lemma overlap (h : Free B) (hd : d ≠ 0) (h2 : d+d ≠ 0) :
    (depart B d ∩ depart B (-d)).card ≤ r B (d+d+d) := by
  let middle : G → G := fun t => if t+d ∈ B then t+d else t+(d+d)
  suffices depart B d ∩ depart B (-d) ⊆ (tails B (d+d+d)).image middle from
    (card_le_card this).trans card_image_le
  intro a ha
  have hh := depart_sub B d (mem_inter.mp ha).1
  simp only [mem_inter, depart, mem_union, tails, mem_filter, hh, true_and] at ha
  by_cases hx : a + -d ∈ B
  · have hnext := ha.1.resolve_left (fun ht => no_both h hd hh hx ht)
    refine mem_image.mpr ⟨a + -d, mem_filter.mpr ⟨hx,?_⟩,?_⟩
    · rw [show a + -d + (d+d+d) = a + (d+d) by abel]
      exact hnext
    · simp [middle, hh]
  · have hprev : a + -(d+d) ∈ B := by simpa using ha.2.resolve_left hx
    have hnext := ha.1.resolve_right (fun ht => no_both h h2 hh hprev ht)
    refine mem_image.mpr ⟨a + -(d+d), mem_filter.mpr ⟨hprev,?_⟩,?_⟩
    · rw [show a + -(d+d) + (d+d+d) = a+d by abel]
      exact hnext
    · unfold middle
      rw [show a + -(d+d) + d = a + -d by abel, ite_eq_right hx]
      abel

theorem chain (h : Free B) (hd : d ≠ 0) (h2 : d+d ≠ 0) :
    2 * (r B d + r B (d+d)) ≤ B.card + r B (d+d+d) := by
  have hu := card_le_card (union_subset (depart_sub B d) (depart_sub B (-d)))
  have hv := overlap h hd h2
  have hi := card_union_add_card_inter (depart B d) (depart B (-d))
  rw [depart_card h hd, depart_card h (neg_ne_zero.mpr hd), r_neg,
    ← neg_add, r_neg] at hi
  omega

/-- A surplus of endpoints produces an actual directed two-edge path.
Change the sign of the direction when its long edge comes first. -/
theorem turn (h : Free B) (hd : d ≠ 0) (h2 : d+d ≠ 0)
    (hm : B.card < 2*(r B d + r B (d+d))) :
    ∃ a s, (s = d ∨ s = -d) ∧ a ∈ B ∧ a+s ∈ B ∧ a+s+s+s ∈ B := by
  have hu := card_le_card (union_subset (depart_sub B d) (depart_sub B (-d)))
  have hi := card_union_add_card_inter (depart B d) (depart B (-d))
  rw [depart_card h hd, depart_card h (neg_ne_zero.mpr hd), r_neg,
    ← neg_add, r_neg] at hi
  have hp : 0 < (depart B d ∩ depart B (-d)).card := by omega
  obtain ⟨b,hb⟩ := card_pos.mp hp
  have hb' := depart_sub B d (mem_inter.mp hb).1
  simp only [mem_inter, depart, mem_union, tails, mem_filter, hb', true_and] at hb
  rcases hb.2 with hm|hm
  · have he := hb.1.resolve_left (fun he => no_both h hd hb' hm he)
    refine ⟨b + -d,d,Or.inl rfl,hm,by simpa using hb',?_⟩
    rwa [show b + -d+d+d+d = b+(d+d) by abel]
  · have hp' := hb.1.resolve_right (fun he => no_both h h2 hb' (by simpa using hm) he)
    refine ⟨b+d,-d,Or.inr rfl,hp',by simpa using hb',?_⟩
    rwa [show b+d+ -d+ -d+ -d = b+(-d + -d) by abel]

end Reflection
