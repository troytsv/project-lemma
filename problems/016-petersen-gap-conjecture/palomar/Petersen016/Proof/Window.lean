module

public import Petersen016.Proof.Splice
public import Mathlib.Tactic

@[expose] public section

namespace PetersenGap

abbrev Col := Fin 3 × Fin 3

def gap (a b c : ℕ) : ℕ := max a (max b c) - min a (min b c)

def outer (s : ℕ → Col) (j : ℕ) : ℕ :=
  gap (s (j-1)).1.val (s (j+1)).1.val (s j).2.val

def inner (k : ℕ) (s : ℕ → Col) (j : ℕ) : ℕ :=
  gap (s (j-k)).2.val (s (j+k)).2.val (s j).1.val

def goodAt (k : ℕ) (s : ℕ → Col) : Prop :=
  outer s k ≠ outer s (k+1) ∧ outer s k ≠ inner k s k ∧ inner k s k ≠ inner k s (k+k)

instance (k : ℕ) (s : ℕ → Col) : Decidable (goodAt k s) := by unfold goodAt; infer_instance

def GoodWord (n k : ℕ) (w : ℕ → Col) : Prop :=
  ∀ i : Fin n, goodAt k (fun t => w ((i.val+t)%n))

instance (n k : ℕ) (w : ℕ → Col) : Decidable (GoodWord n k w) := by unfold GoodWord; infer_instance

def alt (i : ℕ) : Col := (⟨i%2, by omega⟩,1)

theorem goodAt_congr {k : ℕ} (hk : 0 < k) {s t : ℕ → Col}
    (h : ∀ j ≤ 3*k, s j = t j) (hs : goodAt k s) : goodAt k t := by
  unfold goodAt outer inner at *
  simpa only [h _ (show k-1 ≤ 3*k by omega), h _ (show k+1 ≤ 3*k by omega),
    h _ (show k ≤ 3*k by omega), h _ (show k+1-1 ≤ 3*k by omega),
    h _ (show k+1+1 ≤ 3*k by omega), h _ (show k-k ≤ 3*k by omega),
    h _ (show k+k ≤ 3*k by omega), h _ (show k+k-k ≤ 3*k by omega),
    h _ (show k+k+k ≤ 3*k by omega)] using hs

theorem extend {k n : ℕ} (hk : 0<k) (hn : 3*k+2 ≤ n)
    (w : ℕ → Col) (hw : GoodWord n k w) (ha : ∀ i < 3*k+2, w i = alt i) :
    ∀ r : ℕ, ∃ v, GoodWord (n+2*r) k v ∧ ∀ i < 3*k+2, v i = alt i := by
  have per (i : ℕ) : alt (i+2) = alt i := by simp [alt]
  intro r
  induction r with
  | zero => simpa using (show ∃ v, GoodWord n k v ∧ ∀ i < 3*k+2, v i=alt i from ⟨w,hw,ha⟩)
  | succ r ih =>
    obtain ⟨v,hv,hpre⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨PeriodicSplice.insert2 v alt, ?_, PeriodicSplice.insert2_preserves_prefix per hpre⟩
    intro i
    obtain ⟨j,hj,h⟩ := PeriodicSplice.insert2_windows (n:=n+2*r) (by omega : 3*k+2 ≤ n+2*r)
      per hpre i.val i.isLt
    exact goodAt_congr hk (fun t ht => (h t ht).symm) (hv ⟨j,hj⟩)

end PetersenGap
