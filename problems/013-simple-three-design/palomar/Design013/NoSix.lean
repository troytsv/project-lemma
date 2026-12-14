module

public import Design013.SixProfiles
public import Design013.SixAsym
public import Design013.SixKThree
public import Design013.SixSymShape

@[expose] public section

open Finset
namespace Design16.FourthOrder
open SixProfiles

private theorem marked_count (F : Finset Points) (K : Points) (i : ℕ) (R : Points) :
    SixMarked.n F K i R = count F K R i := by
  simp only [SixMarked.n,SixMarked.hit,SixMarked.bucket,filter_filter,count,layer,and_comm]

private theorem count_outside (F : Finset Points) (K R : Points) (i : ℕ) :
    outside_count F K R i = count F K R i := rfl

private theorem rooted_impossible (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (xy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F) : False := by
  have high (B : Points) (hB : B ∈ F) (h : 4 < (K ∩ B).card) :
      B = insert x K ∨ B = insert y K := by
    by_contra! hn
    exact (Nat.not_lt_of_ge (other_overlap F K x y sz bal hk hx xy ha hb B hB hn.1 hn.2)) h
  obtain ⟨joint, cases⟩ := classify F K x y sz bal hk hx hy xy ha hb
  dsimp only at cases
  simp only [histogram,Prod.mk.injEq] at cases joint
  rcases cases with c | c | c | c | c | c
  rotate_left 3
  · apply SixAsym.exclude F K x y sz bal hk hx hy xy ha hb <;>
      simp only [count_outside] <;> omega
  · apply SixAsym.exclude F K y x sz bal hk hy hx xy.symm hb ha <;>
      simp only [count_outside, show ({y,x} : Points) = {x,y} by ext z; simp [or_comm]] <;> omega
  · apply no_six_equal_four_counts F K x y sz bal hk hx hy xy high <;>
      simp only [marked_count] <;> omega
  all_goals
    apply no_six_three F K x y sz bal hk hx hy xy high <;>
      simp only [marked_count] <;> omega

/-- In a simple 3-(16,7,5) design distinct blocks have at most five points in common. -/
theorem block_intersection_le_five (F : Finset Points) (A B : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (ha : A ∈ F) (hb : B ∈ F) (ab : A ≠ B) : (A ∩ B).card ≤ 5 := by
  classical
  let K := A ∩ B
  by_contra! tooLarge
  have strict : (A ∩ B).card < A.card := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_left,?_⟩
    intro eq
    exact ab (eq_of_subset_of_card_le (inter_eq_left.mp eq) (by rw [sz A ha,sz B hb]))
  have sa := sz A ha
  have hk : K.card = 6 := by change (A ∩ B).card = 6; omega
  have split (E : Points) (he : E ∈ F) (inc : K ⊆ E) :
      ∃ x, x ∉ K ∧ insert x K = E := by
    have one : (E \ K).card = 1 := by rw [card_sdiff_of_subset inc,sz E he,hk]
    obtain ⟨x,eq⟩ := card_eq_one.mp one
    have hmem : x ∈ E \ K := eq ▸ mem_singleton_self _
    exact ⟨x,(mem_sdiff.mp hmem).2,by
      simpa only [eq,singleton_union] using sdiff_union_of_subset inc⟩
  obtain ⟨x,hx,ax⟩ := split A ha inter_subset_left
  obtain ⟨y,hy,byy⟩ := split B hb inter_subset_right
  have xy : x ≠ y := by rintro rfl; exact ab (ax.symm.trans byy)
  exact rooted_impossible F K x y sz bal hk hx hy xy (ax ▸ ha) (byy ▸ hb)

/-- Projecting onto any thirteen or more of the labelled points preserves all eighty blocks. -/
theorem deleting_three_points_injective (F : Finset Points) (D A B : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (small : D.card ≤ 3) (ha : A ∈ F) (hb : B ∈ F)
    (same : A \ D = B \ D) : A = B := by
  by_contra different
  have c := block_intersection_le_five F A B sz bal ha hb different
  have da := card_sdiff_add_card_inter A B
  have db := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at db
  have only (X Y : Points) (eq : X \ D = Y \ D) : X \ Y ⊆ D := by
    intro u hu
    obtain ⟨ux,uy⟩ := mem_sdiff.mp hu
    by_contra ud
    have mem : u ∈ X \ D := mem_sdiff.mpr ⟨ux,ud⟩
    exact uy (mem_sdiff.mp (eq ▸ mem)).1
  have within := card_le_card (union_subset (only A B same) (only B A same.symm))
  have disj : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  rw [card_union_of_disjoint disj] at within
  rw [sz A ha] at da
  rw [sz B hb] at db
  omega

end Design16.FourthOrder
