module

public import Lemma040.HSValue
public import Lemma040.PJStep

@[expose] public section

namespace Cov.HighSuffix
set_option autoImplicit false

def incidence : List Nat → List Nat → Nat → Nat
  | a :: A, v :: u, i => (if a.testBit i then v else 0) + incidence A u i
  | _, _, _ => 0

/-- Copy each row's weight onto every one of its labels, in bit order. -/
def rates (A u : List Nat) : List Nat :=
  (List.range 16).map (incidence A u)

theorem rate_len (A u : List Nat) : (rates A u).length = 16 := by
  simp [rates]

private theorem splitRate (I : List Nat) (q : Nat → Bool) (a v : Nat) (A u : List Nat) :
    (I.map (fun i => if q i then incidence (a :: A) (v :: u) i else 0)).sum =
    (I.filter (fun i => a.testBit i && q i)).length * v +
      (I.map (fun i => if q i then incidence A u i else 0)).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.filter_cons]
    cases ha : a.testBit i <;> cases q i <;>
      simp [incidence, ha, Nat.succ_mul] <;> omega

theorem rate_sum {A u : List Nat} (len : A.length = u.length)
    (four : ∀ a ∈ A, Cov.Four a) : (rates A u).sum = 4 * u.sum := by
  induction A generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons => simp at len
  | cons a A ih =>
    cases u with
    | nil => simp at len
    | cons v u =>
      have h : (rates (a :: A) (v :: u)).sum = Cov.count 16 a * v + (rates A u).sum := by
        simpa [rates, Cov.count] using splitRate (List.range 16) (fun _ => true) a v A u
      rw [h, (four a (.head _)).2, ih (u := u) (by simpa using len)
        (fun b hb => four b (.tail a hb)), List.sum_cons, Nat.mul_add]

private theorem value_rates (A u : List Nat) (x : Nat) :
    value (rates A u) x =
      ((List.range 16).map (fun i => if x.testBit i then incidence A u i else 0)).sum := by
  unfold value
  apply congrArg (fun l : List Nat => l.sum)
  apply List.map_congr_left
  intro i hi
  simp [rates, List.getElem?_range (List.mem_range.mp hi)]

private theorem shared {x a : Nat} (hit : Cov.Meets x a) :
    ((List.range 16).filter (fun i => a.testBit i && x.testBit i)).length =
      Cov.coeff a x + 1 := by
  obtain ⟨i, hi, hx, ha⟩ := hit
  have mem : i ∈ (List.range 16).filter (fun j => a.testBit j && x.testBit j) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi, Bool.and_eq_true_iff.mpr ⟨ha,hx⟩⟩
  unfold Cov.coeff
  symm
  apply Nat.sub_add_cancel
  generalize (List.range 16).filter (fun j => a.testBit j && x.testBit j) = L at mem ⊢
  cases L with
  | nil => simp at mem
  | cons => simp

theorem rate_at {A u : List Nat} {x : Nat} (len : A.length = u.length)
    (hits : ∀ a ∈ A, Cov.Meets x a) :
    value (rates A u) x = u.sum + Cov.column A u x := by
  induction A generalizing u with
  | nil =>
    cases u with
    | nil =>
      rw [value_rates]
      simp only [incidence, ite_self]
      rfl
    | cons => simp at len
  | cons a A ih =>
    cases u with
    | nil => simp at len
    | cons v u =>
      have tail := ih (u := u) (by simpa using len) (fun b hb => hits b (.tail a hb))
      rw [value_rates] at tail ⊢
      rw [splitRate (List.range 16) (fun i => x.testBit i) a v A u, tail,
        shared (hits a (.head _)), Nat.succ_mul, List.sum_cons, Cov.column_cons]
      omega

end Cov.HighSuffix
