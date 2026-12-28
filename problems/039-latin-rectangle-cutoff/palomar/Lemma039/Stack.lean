module

public import Lemma039.GroupScore
public import Lemma039.Split

@[expose] public section

open Finset
namespace LatinGrid
variable {a b k n : ℕ} [NeZero a] [NeZero b]

abbrev Layout (k n : ℕ) := Rows (Fin k) n
abbrev GroupIndex (a b : ℕ) := ZMod a ⊕ ZMod b
abbrev Choices (a b n : ℕ) := Draw a n × Draw b n

noncomputable def index (h : a+b=k) : Fin k ≃ GroupIndex a b :=
  Fintype.equivOfCardEq (by simp [GroupIndex,ZMod.card,h])

noncomputable def stack (e : Fin k ≃ GroupIndex a b) (z : Choices a b n) :
    Layout k n := fun i => Sum.elim (placed z.1) (placed z.2) (e i)

theorem stack_sum (e : Fin k ≃ GroupIndex a b) (f : GroupIndex a b → ℚ) :
    ∑ i, f (e i) = (∑ i : ZMod a, f (.inl i)) + ∑ i : ZMod b, f (.inr i) := by
  rw [e.sum_comp, Fintype.sum_sum_type]

theorem stack_dist (e : Fin k ≃ GroupIndex a b) (z : Choices a b n) (x y : Fin n) :
    rowDist (stack e z) x y = rowDist (placed z.1) x y + rowDist (placed z.2) x y :=
  stack_sum e (fun s => |((Sum.elim (placed z.1) (placed z.2) s x).val:ℚ) -
    (Sum.elim (placed z.1) (placed z.2) s y).val|)

theorem stack_pair {x y : Fin n} (hxy : x ≠ y)
    (h : a+b=k) (hkn : k ≤ n) (ha : sigma a ≤ 4) (hb : sigma b ≤ 4)
    (e : Fin k ≃ GroupIndex a b) :
    avg (fun z : Choices a b n => |rowDist (stack e z) x y - distanceTarget k n|) ≤
      74*n := by
  let f {m : ℕ} [NeZero m] (s : Draw m n) :=
    |rowDist (placed s) x y - distanceTarget m n|
  have upper (z : Choices a b n) :
      |rowDist (stack e z) x y - distanceTarget k n| ≤ f z.1 + f z.2 := by
    have eq : distanceTarget k n = distanceTarget a n + distanceTarget b n := by
      rw [← h]
      simp only [distanceTarget,Nat.cast_add]
      ring
    rw [stack_dist,eq,add_sub_add_comm]
    exact abs_add_le _ _
  refine (ave_mono upper).trans ?_
  rw [avg_product_add]
  have hz : (a:ℚ)+b ≤ n := by exact_mod_cast (show a+b ≤ n by omega)
  have h1 : avg (f (m:=a)) ≤ 32*n+10*a := group_cost hxy ha (by omega)
  have h2 : avg (f (m:=b)) ≤ 32*n+10*b := group_cost hxy hb (by omega)
  linarith only [hz,h1,h2]

def raw (P : Layout k n) : ℚ :=
  ∑ x, ∑ y, if x < y then |rowDist P x y - distanceTarget k n| else 0

theorem raw_twice (P : Layout k n) :
    2*raw P = ∑ x, ∑ y, if x = y then 0 else |rowDist P x y - distanceTarget k n| := by
  let f (u v : Fin n) := |rowDist P u v - distanceTarget k n|
  have hs (u v : Fin n) : f u v = f v u := by
    have d : rowDist P u v = rowDist P v u :=
      sum_congr rfl (fun _ _ => abs_sub_comm _ _)
    unfold f
    rw [d]
  have h (u v : Fin n) : (if u = v then 0 else f u v) =
      (if u < v then f u v else 0) + (if v < u then f v u else 0) := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, hs u v]
  change 2 * (∑ x, ∑ y, if x < y then f x y else 0) =
    ∑ x, ∑ y, if x = y then 0 else f x y
  simp_rw [h,sum_add_distrib]
  rw [sum_comm (f := fun u v : Fin n => if v < u then f v u else 0), two_mul]

theorem stack_cost (h : a+b=k) (hkn : k ≤ n) (ha : sigma a ≤ 4) (hb : sigma b ≤ 4)
    (e : Fin k ≃ GroupIndex a b) :
    avg (fun z : Choices a b n => raw (stack e z)) ≤ 38*(n:ℚ)^3 := by
  have h2 : 2*avg (fun z : Choices a b n => raw (stack e z)) ≤
      ∑ _x : Fin n, ∑ _y : Fin n, (74:ℚ)*n := by
    rw [← ave_mul]
    simp only [raw_twice,ave_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases hxy : x = y
    · simp only [ite_eq_left hxy, ave_const]
      positivity
    · simp only [ite_eq_right hxy]
      exact stack_pair hxy h hkn ha hb e
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith only [h2, show 0 ≤ (n:ℚ)^3 by positivity]

theorem expected_raw (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ a b : ℕ, ∃ _ : NeZero a, ∃ _ : NeZero b, a+b=k ∧ sigma a ≤ 4 ∧ sigma b ≤ 4 ∧
      ∃ e : Fin k ≃ GroupIndex a b,
        avg (fun z : Choices a b n => raw (stack e z)) ≤ 38*(n:ℚ)^3 := by
  obtain ⟨i,j,hi,hj,h,h₁,h₂⟩ := good_split k hk
  let _ : NeZero i := ⟨hi.ne'⟩
  let _ : NeZero j := ⟨hj.ne'⟩
  exact ⟨i,j,inferInstance,inferInstance,h,h₁,h₂,index h,stack_cost h hkn h₁ h₂ _⟩

theorem some_raw (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ P : Layout k n, raw P ≤ 38*(n:ℚ)^3 := by
  obtain ⟨i,j,_,_,_,_,_,e,h⟩ := expected_raw k n hk hkn
  obtain ⟨z,hz⟩ := ave_has (fun z : Choices i j n => raw (stack e z))
  exact ⟨_,hz.trans h⟩

end LatinGrid
