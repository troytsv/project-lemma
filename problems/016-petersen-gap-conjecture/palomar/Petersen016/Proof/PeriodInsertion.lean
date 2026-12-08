module

public import Petersen016.Proof.Physical

@[expose] public section

namespace PetersenGap

/-- The first W letters agree with the W letters starting d places later. -/
def matchingPrefix {α : Type*} (W d : ℕ) (w : ℕ → α) : Prop :=
  ∀ j : Fin W, w (j.val+d) = w j.val

instance {α : Type*} [DecidableEq α] (W d : ℕ) (w : ℕ → α) :
    Decidable (matchingPrefix W d w) := by unfold matchingPrefix; infer_instance

def insertBlock {α : Type*} (d : ℕ) (w : ℕ → α) (i : ℕ) :=
  if i < d then w i else w (i-d)

private theorem same_prefix {α : Type*} {W d : ℕ} {w : ℕ → α}
    (h : matchingPrefix W d w) {i : ℕ} (hi : i < W+d) : insertBlock d w i = w i := by
  by_cases hd : i < d
  · simp [insertBlock, hd]
  · have e := h ⟨i-d, by omega⟩
    simpa only [insertBlock,ite_eq_right hd,show i-d+d=i by omega] using e.symm

theorem insertion_windows {α : Type} (W n d : ℕ) (w : ℕ → α)
    (hn : W+d ≤ n) (h : matchingPrefix W d w) :
    ∀ i < n+d, ∃ j < n, ∀ t ≤ W, insertBlock d w ((i+t)%(n+d)) = w ((j+t)%n) := by
  intro i hi
  by_cases hs : i < d
  · refine ⟨i,by omega,fun t ht => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : i+t<n+d),Nat.mod_eq_of_lt (by omega : i+t<n)]
    exact same_prefix h (by omega)
  · refine ⟨i-d,by omega,fun t ht => ?_⟩
    by_cases hb : i+t < n+d
    · rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (by omega : i-d+t<n),insertBlock,
        ite_eq_right (by omega : ¬i+t<d),show i+t-d=i-d+t by omega]
    · have e : (i+t)%(n+d) = i+t-(n+d) := by
        rw [Nat.mod_eq_sub_mod (by omega : n + d ≤ i + t), Nat.mod_eq_of_lt (by omega : i+t-(n+d)<n+d)]
      have f : (i-d+t)%n = i+t-(n+d) := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ i - d + t),Nat.mod_eq_of_lt (by omega : i-d+t-n<n)]
        omega
      rw [e,f]
      exact same_prefix h (by omega)

/-- An accepted cyclic gap word with a matching prefix gives a whole arithmetic progression. -/
theorem extendByPeriod {n k d : ℕ} (hk : 0<k) (hn : 3*k+d≤n) (w : ℕ → Col)
    (hw : GoodWord n k w) (hm : matchingPrefix (3*k) d w) (r : ℕ) :
    ∃ v, GoodWord (n+d*r) k v ∧ matchingPrefix (3*k) d v ∧ ∀ i, ∃ j, v i = w j := by
  induction r with
  | zero => exact ⟨w,by simpa using hw,hm,fun i => ⟨i,rfl⟩⟩
  | succ r ih =>
    obtain ⟨v,hv,h,letters⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨insertBlock d v,?_,?_,?_⟩
    · intro i
      obtain ⟨j,hj,ht⟩ := insertion_windows (3*k) (n+d*r) d v (by omega) h i.val i.isLt
      exact goodAt_congr hk (fun a ha => (ht a ha).symm) (hv ⟨j,hj⟩)
    · intro j
      rw [same_prefix h (by omega : j.val+d<3*k+d),same_prefix h (by omega : j.val<3*k+d)]
      exact h j
    · intro i
      unfold insertBlock
      split <;> apply letters

end PetersenGap
