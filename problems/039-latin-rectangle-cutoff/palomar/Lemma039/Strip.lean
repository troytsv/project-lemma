module

public import Lemma039.Overload
public import Lemma039.Sparse

@[expose] public section

open Finset
namespace LatinGrid

/-- Ordinary bins of width w followed by a final bin of length in [w,2w].
The last bin is separate even when n is an exact multiple of w. -/
structure Strip (n w : ℕ) where
  last : ℕ
  pos : 0 < w
  many : 3 ≤ last
  room : last*w + w ≤ n
  cap : n ≤ last*w + 2*w

abbrev Coin (w : ℕ) := Fin (2*w)

namespace Strip
variable {n w : ℕ}

def make (hw : 0 < w) (hn : 4*w ≤ n) : Strip n w := by
  have ht : 4 ≤ n/w := (Nat.le_div_iff_mul_le hw).mpr hn
  refine ⟨n/w-1,hw,by omega,?_,?_⟩
  · rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (by
      simpa only [one_mul] using Nat.mul_le_mul_right w (show 1 ≤ n/w by omega))]
    exact Nat.div_mul_le_self n w
  · have h := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (n/w))
    rw [Nat.succ_mul] at h
    rw [Nat.sub_mul,one_mul]
    omega

variable (g : Strip n w)
abbrev Idx := Fin (g.last+1)
def lo (d : g.Idx) := d.val*w
def hi (d : g.Idx) := if d.val < g.last then g.lo d + w else n
def len (d : g.Idx) := g.hi d - g.lo d

theorem count : g.last+1 ≤ n := by
  have h := Nat.mul_le_mul_left (g.last+1) g.pos
  rw [Nat.mul_one,Nat.succ_mul] at h
  exact h.trans g.room

theorem bounds (d : g.Idx) :
    g.lo d + w ≤ g.hi d ∧ g.hi d ≤ g.lo d + 2*w ∧ g.hi d ≤ n := by
  have hl : d.val ≤ g.last := Nat.le_of_lt_succ d.isLt
  have hu := Nat.mul_le_mul_right w hl
  have h := g.room
  have h' := g.cap
  unfold hi lo
  split
  · omega
  · rw [show d.val = g.last by omega]
    omega

theorem lengths (d : g.Idx) : w ≤ g.len d ∧ g.len d ≤ 2*w := by
  have := g.bounds d
  unfold len
  omega

def base (p : Fin n) : g.Idx := ⟨min (p.val/w) g.last,by omega⟩

theorem base_spec (p : Fin n) :
    g.lo (g.base p) ≤ p.val ∧ p.val < g.hi (g.base p) := by
  have hl := Nat.mul_le_mul_right w (min_le_left (p.val/w) g.last)
  refine ⟨hl.trans (Nat.div_mul_le_self p.val w),?_⟩
  unfold hi
  split
  · have h : min (p.val/w) g.last < g.last := by assumption
    have eq : (g.base p).val = p.val/w := by change min _ _ = _; omega
    rw [lo,eq,← Nat.succ_mul,← Nat.div_lt_iff_lt_mul g.pos]
    exact Nat.lt_succ_self _
  · exact p.isLt

theorem consecutive {d e : g.Idx} (h : d.val + 1 = e.val) : g.hi d = g.lo e := by
  rw [hi,ite_eq_left (show d.val < g.last by omega),lo,lo,← h,Nat.succ_mul]

theorem separate {d e : g.Idx} (h : d.val + 2 ≤ e.val) : g.hi d + w ≤ g.lo e := by
  rw [hi,ite_eq_left (show d.val < g.last by omega),lo,lo,← Nat.succ_mul,← Nat.succ_mul]
  exact Nat.mul_le_mul_right w h

theorem base_iff (p : Fin n) (d : g.Idx) :
    g.base p = d ↔ g.lo d ≤ p.val ∧ p.val < g.hi d := by
  constructor
  · rintro rfl
    exact g.base_spec p
  intro h
  have hs := g.base_spec p
  apply Fin.ext
  rcases lt_trichotomy (g.base p).val d.val with ht|ht|ht
  · have hh : g.hi (g.base p) ≤ g.lo d := by
      rw [hi,ite_eq_left (show (g.base p).val < g.last by omega),lo,lo,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ht
    omega
  · exact ht
  · have hh : g.hi d ≤ g.lo (g.base p) := by
      rw [hi,ite_eq_left (show d.val < g.last by omega),lo,lo,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ht
    omega

end Strip
end LatinGrid
