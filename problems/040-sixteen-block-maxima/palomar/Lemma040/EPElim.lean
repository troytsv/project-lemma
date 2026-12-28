module

public import Lemma040.EPShape
public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Family} {w : Mask → Nat}

theorem projection (g : Geometry) (h : Weighted k v A w)
    (sub : eight ⊆ A) {T : Mask} (t : T ∈ A) : Shape (T ∩ range 12) := by
  apply g _ inter_subset_right
  intro P p
  have inside := (show ∀ Q ∈ eight, Q ⊆ range 12 by decide) P p
  obtain ⟨y,hy⟩ := h.meet T t P (sub p)
  obtain ⟨yt,yp⟩ := mem_inter.mp hy
  exact ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨yt,inside yp⟩,yp⟩⟩

theorem line_size : ∀ i ∈ range 4, (lines i).card = 3 := by decide

/-- A triple avoiding the fourth label must meet the class. Parallel
classes partition the core, so this triple supplies all three contacts. -/
private theorem triple_contacts {T F : Mask} {i x : Nat} (hi : i ∈ range 4)
    (incl : lines i ⊆ F) (form : F = insert x (lines i)) (avoid : x ∉ T)
    (meet : (T ∩ F).Nonempty) (shape : Shape (T ∩ range 12))
    (small : (T ∩ range 12).card = 3) : 3 ≤ (T ∩ F).card := by
  obtain ⟨y,hy⟩ := meet
  obtain ⟨yt,yf⟩ := mem_inter.mp hy
  rw [form] at yf
  have yi := (mem_insert.mp yf).resolve_left (by rintro rfl; exact avoid yt)
  have core := (show ∀ r ∈ range 4, lines r ⊆ range 12 by decide) i hi
  obtain ⟨j,_,eq⟩ := shape.triple small
  have yj : y ∈ lines j := by
    rw [← eq]
    exact mem_inter.mpr ⟨yt,core yi⟩
  have same : i = j := by
    simp only [lines,mem_insert,mem_singleton] at yi yj
    omega
  have allT : lines i ⊆ T := by
    rw [same,← eq]
    exact inter_subset_left
  rw [← line_size i hi]
  exact card_le_card (fun _ hz => mem_inter.mpr ⟨allT hz,incl hz⟩)

/-- Charge two per core label, one per contact with the four and two
extra on its fourth label. Every mask pays at least nine per point. -/
theorem no_class (g : Geometry) (h : Weighted k v A w) (hk : 0 < k)
    (hv : 41*k ≤ 12*v) (sub : eight ⊆ Weighted.fours A) :
    ∀ S ∈ Weighted.fours A, Free S := by
  intro F hf i hi incl
  have allA : eight ⊆ A := Subset.trans sub (filter_subset _ _)
  rw [Weighted.fours] at hf
  obtain ⟨f,size⟩ := mem_filter.mp hf
  have classSize := line_size i hi
  have pos : 0 < (F \ lines i).card := by
    rw [card_sdiff_of_subset incl]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨xf,xout⟩ := mem_sdiff.mp hx
  have form : F = insert x (lines i) := by
    refine (eq_of_subset_of_card_le (insert_subset xf incl) ?_).symm
    rw [card_insert_of_notMem xout]
    omega
  have charge : (∑ T ∈ A, 9*w T) ≤
      ∑ T ∈ A, (2*((T ∩ range 12).card*w T) + (T ∩ F).card*w T +
        2*(if x ∈ T then w T else 0)) := by
    refine sum_le_sum fun T t => ?_
    have sh := projection g h allA t
    have low := sh.lower
    have three := Nat.mul_le_mul_right (w T) low
    have one := h.hit t f
    by_cases present : x ∈ T
    · rw [ite_eq_left present]
      omega
    rw [ite_eq_right present]
    by_cases small : (T ∩ range 12).card = 3
    · have extra := Nat.mul_le_mul_right (w T)
        (triple_contacts hi incl form present (h.meet T t F f) sh small)
      omega
    have four := Nat.mul_le_mul_right (w T) (show 4 ≤ (T ∩ range 12).card by omega)
    omega
  simp only [sum_add_distrib,← mul_sum,h.total] at charge
  have core := h.on_mask (range 12) (by decide)
  rw [card_range] at core
  have contacts := h.on_mask F (h.sub F f)
  rw [size] at contacts
  have cap := h.cap x (h.sub F f xf)
  have low : 9*v ≤ 2*(12*k) + 4*k + 2*k :=
    charge.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 core) contacts)
      (Nat.mul_le_mul_left 2 cap))
  clear charge core contacts cap
  omega

end Capacity16.Pencil8
