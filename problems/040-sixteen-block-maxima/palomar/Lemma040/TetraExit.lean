module

public import Lemma040.TetraPay
public import Lemma040.TetraDual
public import Lemma040.TetraValue

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem rows_cost {k v : Nat} {A : Family} {w : Row → Nat}
    (h : Weighted k v A w) (eq : fours A = seven) :
    ∀ S ∈ A, 5 ≤ S.card → 28 ≤ cost S :=
  fun S s large => price_floor (h.sub S s) (hit_all h eq s) large

/-- All seven fours are present in the original family. Larger rows are unrestricted. -/
theorem bound (k v : Nat) (A : Family) (w : Row → Nat) (hk : 3 ≤ k)
    (hv : 41*k ≤ 12*v) (h : Weighted k v A w) (eq : fours A = seven) :
    8*v ≤ 27*k + 2*((4*k-v)/3) :=
  primary h hk hv eq (rows_cost h eq)

theorem small_diag {w : Row → Nat} (sum : (∑ D ∈ diags, w D) = 10) :
    ∃ D ∈ diags, w D ≤ 3 := by
  by_contra fail
  have high : ∀ D ∈ diags, 4 ≤ w D := by
    intro D d
    by_contra bad
    exact fail ⟨D,d,by omega⟩
  have a : (∑ _D ∈ diags, 4 : Nat) ≤ ∑ D ∈ diags, w D := sum_le_sum high
  have z : (∑ _D ∈ diags, 4 : Nat) = diags.card * 4 := sum_const_nat fun _ _ => rfl
  rw [z,diags_card,sum] at a
  omega

/-- For this integer pair the first price alone ties. A second one depends
only on a small diagonal and the omitted tags, including the empty case. -/
theorem no82 (A : Family) (w : Row → Nat) (h : Weighted 24 82 A w)
    (eq : fours A = seven) : False := by
  obtain ⟨u,z,tight⟩ := tight82 h eq (rows_cost h eq)
  obtain ⟨D,d,small⟩ := small_diag z
  let g : Nat := if (omitted A D).card = 0 then 4 else 2
  exact dual (g := g) (c := (omitted A D).card) h eq u z d small rfl
    (rate D (omitted A D) g) (budget d (in_tags A D) g) (rate_paid h eq tight d rfl)

theorem upper (k v : Nat) (A : Family) (w : Row → Nat) (hk : 3 ≤ k)
    (hv : 41*k ≤ 12*v) (h : Weighted k v A w) (eq : fours A = seven) :
    7*v < 24*k := by
  have b := bound k v A w hk hv h eq
  omega

theorem no65 (A : Family) (w : Row → Nat) (h : Weighted 19 65 A w)
    (eq : fours A = seven) : False := by
  have b := bound 19 65 A w (by decide) (by decide) h eq
  omega

theorem no137 (A : Family) (w : Row → Nat) (h : Weighted 40 137 A w)
    (eq : fours A = seven) : False := by
  have b := bound 40 137 A w (by decide) (by decide) h eq
  omega

end Capacity16.Tetra
