module

public import Lemma040.Physical
public import Lemma040.Cone

@[expose] public section

namespace Cov.Occ

open Transport

variable {A : List Nat} {x : Nat} {f : Nat → Nat}

/-- Every old row retains its individual membership function. -/
def Fixes (A : List Nat) (f : Nat → Nat) : Prop :=
  ∀ a ∈ A, ∀ i, i < 16 → a.testBit i = a.testBit (f i)

theorem fixed (b : Bij f) (s : Fixes A f) {r : Nat} (hr : r ∈ A) (u : r < 2^16) :
    push f r = r := by
  apply low_ext (below _) u
  intro j hj
  obtain ⟨i, hi, rfl⟩ := b.sur j hj
  exact (sendBit b r hi).symm.trans (s r hr i hi)

theorem push_count (b : Bij f) (x : Nat) :
    count 16 (push f x) = count 16 x := by
  rw [← count_pull b (push f x)]
  apply count_congr
  intro i hi
  exact (pullBit _ _ hi).trans (sendBit b x hi).symm

theorem push_both (b : Bij f) (x r : Nat) :
    count 16 (push f x &&& push f r) = count 16 (x &&& r) := by
  rw [← count_pull b (push f x &&& push f r)]
  apply count_congr
  intro i hi
  rw [pullBit _ _ hi, Nat.testBit_and, Nat.testBit_and, ← sendBit b x hi, ← sendBit b r hi]

theorem contact (b : Bij f) (s : Fixes A f) (x : Nat) {r : Nat} (hr : r ∈ A) :
    coeff (push f x) r = coeff x r := by
  rw [Cone.coeff_eq, Cone.coeff_eq, ← count_pull b (push f x &&& r)]
  apply congrArg (fun n : Nat => n - 1)
  apply count_congr
  intro i hi
  rw [pullBit _ _ hi, Nat.testBit_and, Nat.testBit_and, ← sendBit b x hi, ← s r hr i hi]

theorem push_good (b : Bij f) (s : Fixes A f) (g : Good A x) : Good A (push f x) := by
  refine ⟨⟨below _, (push_count b x).trans g.1.2⟩, ?_, ?_⟩
  · intro h
    have e : x = push f x := low_ext g.1.1 (below _) fun i hi =>
      (sendBit b x hi).trans (s _ h i hi).symm
    exact g.2.1 (e.symm ▸ h)
  intro r hr
  obtain ⟨i, hi, xi, ri⟩ := g.2.2 r hr
  exact ⟨f i, b.bound _ hi, (sendBit b x hi).symm.trans xi, (s r hr i hi).symm.trans ri⟩

theorem copy (b : Bij f) (s : Fixes A f) (x : Nat) :
    Renamed (x :: A) (push f x :: A) := by
  refine ⟨f, b.bound, b.inj, b.sur, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with e | h
    · subst r
      exact ⟨_, .head _, fun _ hi => sendBit b x hi⟩
    exact ⟨r, .tail _ h, s r h⟩
  intro r hr
  rcases List.mem_cons.mp hr with e | h
  · subst r
    exact ⟨x, .head _, fun _ hi => sendBit b x hi⟩
  exact ⟨r, .tail _ h, s r h⟩

theorem push_same (b : Bij f) (B : List Nat) :
    Renamed B (B.map (push f)) := by
  refine ⟨f, b.bound, b.inj, b.sur, ?_, ?_⟩
  · intro r hr
    exact ⟨push f r, List.mem_map.mpr ⟨r, hr, rfl⟩, fun _ h => sendBit b r h⟩
  intro t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  exact ⟨r, hr, fun _ h => sendBit b r h⟩

theorem push_rows (b : Bij f) {B : List Nat} (h : Rows B) :
    Rows (B.map (push f)) := by
  refine ⟨map_unique h.1 _ ?_, ?_⟩
  · intro i j hi hj e
    have li : pull f (push f i) = i := inverse (h.2 i hi) (fun _ t => sendBit b i t)
    have lj : pull f (push f j) = j := inverse (h.2 j hj) (fun _ t => sendBit b j t)
    exact li.symm.trans ((congrArg (pull f) e).trans lj)
  intro t ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
  exact below _

theorem push_family (b : Bij f) {B : List Nat} (h : Family B) :
    Family (B.map (push f)) := by
  refine ⟨push_rows b h.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ⟨below _, (push_count b r).trans (h.2.1 r hr).2⟩
  intro t ht u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  obtain ⟨i, hi, ri, vi⟩ := h.2.2 r hr v hv
  exact ⟨f i, b.bound i hi, (sendBit b r hi).symm.trans ri, (sendBit b v hi).symm.trans vi⟩

/-- Move the tail too. The same permutation may act on every other membership
    pattern, including patterns which have more than four labels. -/
theorem whole (b : Bij f) (s : Fixes A f) (u : Rows A) (x : Nat) (R : List Nat) :
    ((x :: A) ++ R).map (push f) = (push f x :: A) ++ R.map (push f) := by
  have h : A.map (push f) = A := by
    calc
      _ = A.map id := List.map_congr_left (fun _ ha => fixed b s ha (u.2 _ ha))
      _ = A := List.map_id A
  rw [List.map_append, List.map_cons, h]

end Cov.Occ
