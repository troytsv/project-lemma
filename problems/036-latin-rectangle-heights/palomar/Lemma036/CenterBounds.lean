module

public import Lemma036.Capacity

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip
variable {n w : ℕ} (g : Strip n w)

theorem center_bound (p : Fin n) (d : g.Idx) {v : ℕ}
    (hl : g.lo d ≤ p.val + v) (hr : p.val < g.hi d + v) :
    |(p.val:ℚ) - g.center d| ≤ (w:ℚ) + v := by
  have hb := g.bounds d
  have hd : (g.hi d:ℚ) ≤ g.lo d + 2*(w:ℚ) := by exact_mod_cast hb.2.1
  have h1 : (g.lo d:ℚ) ≤ p.val + (v:ℚ) := by exact_mod_cast hl
  have h2 : (p.val:ℚ) + 1 ≤ g.hi d + (v:ℚ) := by exact_mod_cast hr
  rw [center, abs_le]
  constructor <;> linarith only [hd,h1,h2]

theorem native_bound (p : Fin n) :
    |(p.val:ℚ) - g.center (g.base p)| ≤ (w:ℚ) := by
  have h := g.base_spec p
  simpa only [Nat.cast_zero,add_zero] using
    g.center_bound p (g.base p) (v:=0) h.1 h.2

def shift (p : Fin n) (u : Coin w) := g.center (g.land u p) - p.val

theorem shift_bound (p : Fin n) (u : Coin w) : |g.shift p u| ≤ 2*w := by
  let d := g.land u p
  have ha : g.Admits u p d := g.lands u p
  have h1 := g.flap_bound d.val u
  have h2 := g.flap_bound (d.val+1) u
  have h3 := g.bounds d
  unfold Admits at ha
  rw [shift,abs_sub_comm,two_mul]
  exact g.center_bound p d (v:=w) (by omega) (by omega)

theorem inner (p : Fin n) (h : inside (3*w) p) :
    0 < (g.base p).val ∧ (g.base p).val + 1 < g.last := by
  let d := g.base p
  have hb : g.lo d ≤ p.val ∧ p.val < g.hi d := g.base_spec p
  have hl := g.bounds d
  have hw := g.pos
  have hc := g.cap
  unfold inside at h
  change 0 < d.val ∧ d.val + 1 < g.last
  constructor
  · by_contra he
    have : g.lo d = 0 := by rw [lo,show d.val = 0 by omega,zero_mul]
    omega
  · by_contra he
    have ht : g.last*w ≤ g.lo d + w := by
      rw [lo,← Nat.succ_mul]
      exact Nat.mul_le_mul_right w (by omega)
    omega

theorem center_next {d e : g.Idx} (h : d.val + 1 = e.val) (he : e.val < g.last) :
    g.center e = g.center d + w := by
  have eq := g.consecutive h
  have heq : g.hi d = g.lo d + w := by rw [hi,ite_eq_left (by omega)]
  have h' : g.hi e = g.lo e + w := by rw [hi,ite_eq_left he]
  rw [center,center,h',← eq,heq]
  push_cast
  ring

end Strip
end LatinGrid
