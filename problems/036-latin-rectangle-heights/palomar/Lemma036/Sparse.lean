module

public import Lemma036.Window

@[expose] public section

open Finset
namespace LatinGrid
variable {a b k n s : ℕ} [NeZero a] [NeZero b]

def density (k n : ℕ) : ℚ := k / ((n:ℚ)-1)

def Sparse (s : ℕ) (P : Layout k n) : Prop :=
  ∀ (x : Fin n) (l r : ℕ), l ≤ r → r ≤ n →
    window P x l r ≤ density k n * ((r:ℚ)-l) + 1300*s

theorem density_le (hk : 2 ≤ k) (hkn : k < n) : density k n ≤ 1 := by
  have hp : 0 < (n:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [density,div_le_iff₀ hp,one_mul,le_sub_iff_add_le]
  exact_mod_cast hkn

theorem stack_sparse (e : Fin k ≃ GroupIndex a b) (z : Choices a b n)
    (hs : 0 < s) (hk : 2 ≤ k) (h : a+b=k) (hkn : k < n) (good : ¬stackBad s z) :
    Sparse s (stack e z) := by
  intro x l r hl hr
  rcases hl.eq_or_lt with he|ht
  · subst r
    have zero (i : Fin k) :
        ¬(l ≤ (stack e z i x).val ∧ (stack e z i x).val < l) := fun hh => hh.2.not_ge hh.1
    simp only [window,ite_eq_right (zero _),sum_const_zero,sub_self,mul_zero,zero_add]
    positivity
  have eq : window (stack e z) x l r =
      window (placed z.1) x l r + window (placed z.2) x l r := by
    let f (j : GroupIndex a b) := (Sum.elim (placed z.1) (placed z.2) j x).val
    exact stack_sum e (fun j => if l ≤ f j ∧ f j < r then (1:ℚ) else 0)
  have hh : quota s a n l r + quota s b n l r =
      density k n * ((r:ℚ)-l) + density k n * (1280*s) := by
    unfold quota density
    rw [← h,Nat.cast_add]
    ring
  rw [eq]
  apply (add_le_add (window_mass z.1 (fun ha => good (Or.inl ha)) (by omega) x ht hr)
    (window_mass z.2 (fun hb => good (Or.inr hb)) (by omega) x ht hr)).trans
  have hu := mul_le_mul_of_nonneg_right (density_le hk hkn) (show 0 ≤ (1280:ℚ)*s by positivity)
  linarith only [hu,hh,show (1:ℚ) ≤ s by exact_mod_cast hs]

theorem raw_nn (P : Layout k n) : 0 ≤ raw P := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> first | exact le_rfl | exact abs_nonneg _

/-- A single stack has both small imbalance and the interval estimate at every symbol. -/
theorem sparse_rows (hs : 0 < s) (hn : n ≤ s^2) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ P : Layout k n, Sparse s P ∧ raw P ≤ 76*(n:ℚ)^3 := by
  have hp : 0 < n := by omega
  obtain ⟨a,b,_,_,h,ha,hb,e,cost⟩ := expected_raw k n hk hkn.le
  have bad := stack_budget hs hn ha hb (by omega) (by omega)
  obtain ⟨z,hz,hl⟩ := choose_light _ (fun t => raw_nn (stack e t))
    (by positivity : (0:ℚ) < 38*n^3) cost bad
  exact ⟨_,stack_sparse e z hs hk h hkn hz,by linarith only [hl]⟩

end LatinGrid
