module

public import Lemma040.S16Step
public import Lemma040.S16Keys

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {α ι K : Type} [Field K]

def load (F : Finset α) (a : ι → α → Nat) (w : α → K) (i : ι) : K :=
  ∑ x ∈ F, (a i x : K) * w x

def col [DecidableEq ι] (a : ι → α → Nat) (i : ι) : α ⊕ ι → K :=
  Sum.elim (fun x => (a i x : K)) (fun j => if i = j then 1 else 0)

def cost : α ⊕ ι → K := Sum.elim (fun _ => 1) (fun _ => 0)
def lift (F : Finset α) (a : ι → α → Nat) (k : K) (u : α → K) : α ⊕ ι → K :=
  Sum.elim u fun i => k - load F a u i

theorem column_sum [DecidableEq α] [DecidableEq ι] (F : Finset α) (I : Finset ι)
    (a : ι → α → Nat) (v : α ⊕ ι → K) (i : ι) (hi : i ∈ I) :
    (∑ y ∈ keys F I, col a i y * v y) =
      load F a (fun x => v (.inl x)) i + v (.inr i) := by
  rw [key_sum]
  simp [load,col,ite_mul,hi]

theorem objective [DecidableEq α] [DecidableEq ι] (F : Finset α) (I : Finset ι)
    (v : α ⊕ ι → K) :
    (∑ y ∈ keys F I, cost y * v y) = ∑ x ∈ F, v (.inl x) := by
  rw [key_sum]
  simp [cost]

variable [LinearOrder K]

def System (X : Finset α) (I : Finset ι) (a : ι → α → K) (k : K) (w : α → K) : Prop :=
  (∀ x ∈ X, 0 ≤ w x) ∧ ∀ i ∈ I, (∑ x ∈ X, a i x * w x) = k

theorem slack_zero [DecidableEq α] [DecidableEq ι] {F : Finset α} {I : Finset ι}
    {a : ι → α → Nat} {k : K} {v : α ⊕ ι → K}
    (hv : System (keys F I) I (col a) k v) (i : ι) (hi : i ∈ I) :
    v (.inr i) = 0 ↔ load F a (fun x => v (.inl x)) i = k := by
  have eq := hv.2 i hi
  rw [column_sum F I a v i hi] at eq
  constructor
  · intro h
    rwa [h,add_zero] at eq
  · intro h
    rw [h] at eq
    exact add_left_cancel (eq.trans (add_zero _).symm)

variable [IsStrictOrderedRing K]

theorem columns [DecidableEq α] [DecidableEq ι] (F : Finset α) (I : Finset ι)
    (a : ι → α → Nat) (hit : ∀ x ∈ F, ∃ i ∈ I, 0 < a i x) :
    (∀ i ∈ I, ∀ y ∈ keys F I, 0 ≤ (col a i y : K)) ∧
    (∀ y ∈ keys F I, ∃ i ∈ I, 0 < (col a i y : K)) := by
  constructor
  · intro i _ y _
    cases y with
    | inl x => exact Nat.cast_nonneg _
    | inr j =>
      change (0:K) ≤ if i = j then 1 else 0
      split
      · exact zero_le_one
      · exact le_rfl
  · intro y hy
    cases y with
    | inl x =>
      obtain ⟨i,hi,good⟩ := hit x ((mem_left F I x).mp hy)
      exact ⟨i,hi,Nat.cast_pos.mpr good⟩
    | inr j =>
      refine ⟨j,(mem_right F I j).mp hy,?_⟩
      simp [col]

theorem pack [DecidableEq α] [DecidableEq ι] (F : Finset α) (I : Finset ι)
    (a : ι → α → Nat) (k : K) (u : α → K)
    (hu : ∀ x ∈ F, 0 ≤ u x) (cap : ∀ i ∈ I, load F a u i ≤ k) :
    System (keys F I) I (col a) k (lift F a k u) := by
  constructor
  · intro y hy
    cases y with
    | inl x => exact hu x ((mem_left F I x).mp hy)
    | inr i => exact sub_nonneg.mpr (cap i ((mem_right F I i).mp hy))
  · intro i hi
    rw [column_sum F I a _ i hi]
    change load F a u i + (k - load F a u i) = k
    rw [add_comm,sub_add_cancel]

/-- A positive slack consumes exactly one of the available pivot positions. -/
theorem unpack [DecidableEq α] [DecidableEq ι] {F : Finset α} {I : Finset ι}
    {a : ι → α → Nat} {k : K} {v : α ⊕ ι → K}
    (hv : System (keys F I) I (col a) k v) (rigid : Rigid (keys F I) I (col a) v) :
    (∀ x ∈ F, 0 ≤ v (.inl x)) ∧
    (∀ i ∈ I, load F a (fun x => v (.inl x)) i ≤ k) ∧
    (F.filter fun x => 0 < v (.inl x)).card ≤
      (I.filter fun i => load F a (fun x => v (.inl x)) i = k).card := by
  have nn (i : ι) (hi : i ∈ I) : 0 ≤ v (.inr i) := hv.1 _ ((mem_right F I i).mpr hi)
  refine ⟨fun x hx => hv.1 _ ((mem_left F I x).mpr hx),?_,?_⟩
  · intro i hi
    have eq := hv.2 i hi
    rw [column_sum F I a v i hi] at eq
    exact (le_add_of_nonneg_right (nn i hi)).trans_eq eq
  · have bound := rigid_size _ _ _ _ rigid
    rw [key_count] at bound
    have q := card_filter_add_card_filter_not (s:=I) (fun i => 0 < v (.inr i))
    have eq : (I.filter fun i => ¬ 0 < v (.inr i)) =
        I.filter fun i => load F a (fun x => v (.inl x)) i = k := by
      ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hi,h⟩
        exact ⟨hi,(slack_zero hv _ hi).mp (le_antisymm (le_of_not_gt h) (nn i hi))⟩
      · rintro ⟨hi,h⟩
        exact ⟨hi,not_lt.mpr ((slack_zero hv _ hi).mpr h).le⟩
    rw [eq] at q
    omega

end Sparse16
