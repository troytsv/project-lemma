module

public import Lemma036.MarkCost

@[expose] public section

open Finset
namespace LatinGrid
variable {a b k m n : ℕ}

theorem spread_count (S : Finset ℕ) (D : ℚ) (hD : 0 ≤ D)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x:ℚ) - y ≤ D) :
    (#S:ℚ) ≤ 1 + D := by
  rcases S.eq_empty_or_nonempty with he|hn
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have sub : S ⊆ Icc (S.min' hn) (S.max' hn) :=
    fun x hx => mem_Icc.mpr ⟨min'_le S _ hx, le_max' S _ hx⟩
  have hc := card_le_card sub
  rw [Nat.card_Icc] at hc
  have he := S.min'_le_max' hn
  have ht : (#S:ℚ) + (S.min' hn:ℚ) ≤ (S.max' hn:ℚ) + 1 := by
    exact_mod_cast (show #S + S.min' hn ≤ S.max' hn + 1 by omega)
  linarith only [ht,h _ (S.max'_mem hn) _ (S.min'_mem hn)]

def idealPoint (n : ℕ) (p : Route m) (j : ZMod m) := n / (m:ℚ) * tier p j

theorem grid_count [NeZero m] (p : Route m) (hn : 0 < n)
    (r R : ℚ) (hR : 0 ≤ R) :
    (∑ j, if |idealPoint n p j - r| ≤ R then (1:ℚ) else 0) ≤ 1 + 2*R*m/n := by
  have hm := NeZero.pos m
  let S := univ.filter fun j => |idealPoint n p j - r| ≤ R
  have small (t : ℕ) (ht : t ∈ S.image (tier p)) :
      |n / (m:ℚ) * t - r| ≤ R := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hj).2
  rw [sum_boole,← card_image_of_injective _ (tier_inj p)]
  apply spread_count _ _ (by positivity)
  intro x hx y hy
  have hl := (abs_le.mp (small y hy)).1
  have hu := (abs_le.mp (small x hx)).2
  have h : n / (m:ℚ) * x - n / (m:ℚ) * y ≤ 2*R := by linarith only [hl,hu]
  field_simp at h ⊢
  linarith only [h]

def grid (e : Fin k ≃ GroupIndex a b) (z : Choices a b n) : Grid k n :=
  fun i x => Sum.elim (idealPoint n (z.1 x)) (idealPoint n (z.2 x)) (e i)

theorem grid_spaced [NeZero a] [NeZero b] (h : a+b=k) (hn : 0 < n)
    (e : Fin k ≃ GroupIndex a b) (z : Choices a b n) : Spaced (grid e z) := by
  intro x r R hR
  let value : GroupIndex a b → ℚ :=
    Sum.elim (idealPoint n (z.1 x)) (idealPoint n (z.2 x))
  have eq : (#(cluster (grid e z) x r R):ℚ) =
      ∑ i, if |value (e i) - r| ≤ R then (1:ℚ) else 0 := by rw [sum_boole]; rfl
  rw [eq,stack_sum e (fun s => if |value s - r| ≤ R then (1:ℚ) else 0)]
  refine (add_le_add (grid_count (z.1 x) hn r R hR)
    (grid_count (z.2 x) hn r R hR)).trans_eq ?_
  rw [← h,Nat.cast_add]
  ring

end LatinGrid
