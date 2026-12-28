import Broad

open Finset
namespace LatinGrid

/-- Original 3 by 7 entries, read by column. -/
def entrySeven (i : Fin 3) (j : Fin 7) : Fin 7 :=
  ⟨(2*(j.val + i.val)) % 7, Nat.mod_lt _ (by decide)⟩

def locateSeven (i : Fin 3) (x : Fin 7) : Fin 7 :=
  ⟨(4*x.val + 7 - i.val) % 7, Nat.mod_lt _ (by decide)⟩

theorem seven_read : (∀ i j, locateSeven i (entrySeven i j) = j) ∧
    (∀ i x, entrySeven i (locateSeven i x) = x) ∧
    (∀ j i l, entrySeven i j = entrySeven l j → i = l) ∧
    (∀ x i l, locateSeven i x = locateSeven l x → i = l) := by decide

def sevenRows (i : Fin 3) : Equiv.Perm (Fin 7) :=
  ⟨entrySeven i,locateSeven i,seven_read.1 i,seven_read.2.1 i⟩

def seven : LatinRectangle.Rectangle 3 7 where
  pos := fun i => (sevenRows i).symm
  distinctColumns := fun x _ _ he => seven_read.2.2.2 x _ _ he

theorem seven_score :
    LatinRectangle.imbalance seven = 52 ∧ raw sevenRows = 44 := by
  have h : threeN seven.pos = 156 ∧ threeN sevenRows = 132 := by decide
  have h1 := three_cast seven.pos
  have h2 := three_cast sevenRows
  rw [h.1] at h1
  rw [h.2] at h2
  norm_num at h1 h2
  change raw seven.pos = 52 ∧ raw sevenRows = 44
  constructor <;> linarith only [h1,h2]

theorem half_height (k : ℕ) (hk : 2 ≤ k) :
    ∃ R : LatinRectangle.Rectangle k (2*k+1),
      LatinRectangle.imbalance R ≤ 2^50*((2*k+1:ℕ):ℚ)^3 := by
  obtain ⟨R,h⟩ := broad_centers k (2*k+1) 2 hk (by decide) (by omega)
  exact ⟨R,h.trans_eq (by push_cast; ring)⟩

theorem equality_control : (2:ℕ)*3 = (2-1)*(7-1) ∧
    ¬ (2:ℕ)*3 ≤ (2-1)*(6-1) ∧
    (3:ℕ)*4 = (3-1)*(7-1) ∧ ¬(2:ℕ)*4 ≤ (2-1)*(7-1) := by decide

/-- At equality the bin construction has a nonempty range beyond the
elementary estimate k*n^3. This example is arithmetic, not an enumeration. -/
theorem large_control :
    let k : ℕ := 2^51
    let n : ℕ := 2*k+1
    let s : ℕ := 2^26+1
    2*k = (2-1)*(n-1) ∧ n < 4*k+2 ∧ n^2 < k^3 ∧
      4*width 2 s ≤ n ∧ n ≤ s^2 ∧ s^2 ≤ 4*n ∧ 2^46*2^4 < k := by decide

end LatinGrid
