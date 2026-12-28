module

public import Lemma040.GLPrices

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

theorem terms_eq {α : Type} {T : Finset α} {f g : α → Nat}
    (le : ∀ x ∈ T, f x ≤ g x) (same : (∑ x ∈ T, f x) = ∑ x ∈ T, g x)
    {x : α} (hx : x ∈ T) : f x = g x := by
  by_contra neq
  have lt := Nat.lt_of_le_of_ne (le x hx) neq
  exact (Nat.ne_of_lt (sum_lt_sum le ⟨x,hx,lt⟩)) same

def budget (A : Family) (w : Mask → Nat) := ∑ S ∈ A, adjusted S * w S

def fees (A : Family) (w : Mask → Nat) := ∑ i ∈ range 16, second i * Weighted.load A w i

theorem expenses (h : Weighted k v A w) (g : Weighted.fours A = grid7) :
    budget A w = fees A w + 6*(∑ S ∈ spokes, w S) := by
  unfold budget fees adjusted
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (sp_in g),← mul_sum]
  rw [h.price_eq]

theorem charge_ge (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) : 36*v ≤ budget A w := by
  rw [← h.total,mul_sum]
  exact sum_le_sum fun S hs => Nat.mul_le_mul_right _ (charges h k3 large g hs).1

theorem fees_le (h : Weighted k v A w) : fees A w ≤ 117*k := by
  unfold fees
  rw [← h.price_eq]
  simpa only [sum_second] using h.price_le second

theorem constant_sum {α : Type} (T : Finset α) (p : Nat) : (∑ _ ∈ T, p) = T.card*p := by
  rw [card_eq_sum_ones,sum_mul]
  simp only [Nat.one_mul]

theorem spoke_le (h : Weighted k v A w) (g : Weighted.fours A = grid7) :
    (∑ S ∈ spokes, w S) ≤ 6*((4*k-v)/3) := by
  rw [← sp_card, ← constant_sum]
  exact sum_le_sum fun S hs => h.weight_le (sp_in g hs) (sp_four hs)

theorem bound (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) : 4*v ≤ 13*k + 4*((4*k-v)/3) := by
  have := charge_ge h k3 large g
  have := expenses h g
  have := fees_le h
  have := spoke_le h g
  omega

structure Tight (k v : Nat) (A : Family) (w : Mask → Nat) : Prop where
  wt : Weighted k v A w
  grid : Weighted.fours A = grid7
  bridge : link ∈ A
  full : ∀ i ∈ range 16, Weighted.load A w i = k
  spoke : ∀ S ∈ spokes, w S = (4*k-v)/3
  forms : ∀ S ∈ A, S ∈ grid7 ∨ S = link ∨ Trip S

theorem tight (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) (eq : 4*v = 13*k + 4*((4*k-v)/3)) :
    Tight k v A w := by
  have b := charge_ge h k3 large g
  have d := expenses h g
  have f := fees_le h
  have t := spoke_le h g
  refine ⟨h,g,connector h k3 large g,?_,?_,?_⟩
  · intro i hi
    have ef : fees A w = 117*k := by omega
    rw [fees,←sum_second,sum_mul] at ef
    have point := terms_eq (fun j hj => Nat.mul_le_mul_left (second j) (h.load_le j hj)) ef hi
    have plus : 0 < second i := by unfold second; omega
    exact Nat.eq_of_mul_eq_mul_left plus point
  · intro S hs
    have es : (∑ X ∈ spokes, w X) = 6*((4*k-v)/3) := by omega
    rw [← sp_card,← constant_sum] at es
    exact terms_eq (fun X hx => h.weight_le (sp_in g hx) (sp_four hx)) es hs
  · intro S hs
    have eb : 36*v = budget A w := by omega
    rw [←h.total,mul_sum,budget] at eb
    have point := terms_eq (fun X hx => Nat.mul_le_mul_right (w X)
      (charges h k3 large g hx).1) eb hs
    exact (charges h k3 large g hs).2 (Nat.eq_of_mul_eq_mul_right (h.pos S hs) point.symm)

theorem Tight.minimal (d : Tight k v A w) {S X : Mask}
    (ss : S ∈ spokes) (x : X ∈ A) (inc : S ⊆ X) : X = S := by
  by_contra ne
  have b := d.wt.supersets_le (sp_in d.grid ss) (sp_four ss)
  have cover : {X,S} ⊆ A.filter (fun Y => S ⊆ Y) := by
    intro Y hy
    rcases mem_insert.mp hy with a | a
    · subst Y; exact mem_filter.mpr ⟨x,inc⟩
    rw [mem_singleton] at a
    subst Y
    exact mem_filter.mpr ⟨sp_in d.grid ss,Subset.rfl⟩
  have le : (∑ Y ∈ ({X,S} : Family), w Y) ≤ (4*k-v)/3 :=
    le_trans (sum_le_sum_of_subset cover) b
  rw [sum_insert (by simpa only [mem_singleton] using ne),sum_singleton,d.spoke S ss] at le
  have := d.wt.pos X x
  omega

end Capacity16.Grid
