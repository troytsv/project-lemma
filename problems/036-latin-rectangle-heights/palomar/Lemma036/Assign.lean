module

public import Lemma036.Strip

@[expose] public section

namespace LatinGrid
namespace Strip
variable {n w : ℕ} (g : Strip n w)

/-- One uniform number drives all boundaries in a row. -/
def reach (u : Coin w) := (w-u.val)/2

def flap (i : ℕ) (u : Coin w) := if 0 < i ∧ i < g.last then reach u else 0

theorem flap_bound (i : ℕ) (u : Coin w) : 2 * g.flap i u ≤ w := by
  unfold flap reach
  split <;> omega

theorem safe (d : g.Idx) (u : Coin w) :
    g.flap d.val u ≤ g.lo d ∧
    g.lo d + g.flap d.val u ≤ g.hi d - g.flap (d.val+1) u ∧
    g.hi d + g.flap (d.val+1) u ≤ n := by
  have ha := g.flap_bound d.val u
  have hb := g.flap_bound (d.val+1) u
  have hc := g.bounds d
  refine ⟨?_,by omega,?_⟩
  · by_cases he : 0 < d.val
    · have hl : w ≤ g.lo d := by
        simpa only [one_mul,lo] using Nat.mul_le_mul_right w (show 1 ≤ d.val from he)
      omega
    simp only [flap,he,false_and,ite_false,Nat.zero_le]
  · by_cases he : d.val + 1 < g.last
    · have hl : g.hi d ≤ g.last*w := by
        rw [hi,ite_eq_left (show d.val < g.last by omega),lo,← Nat.succ_mul]
        exact Nat.mul_le_mul_right w he.le
      have := g.room
      omega
    simp only [flap,he,and_false,ite_false,add_zero]
    exact hc.2.2

def prev (d : g.Idx) : g.Idx := ⟨d.val-1,by omega⟩
def nextIdx (d : g.Idx) : g.Idx := ⟨min (d.val+1) g.last,by omega⟩

theorem prev_adj {d : g.Idx} (h : 0 < d.val) : (g.prev d).val+1 = d.val :=
  Nat.sub_add_cancel h

theorem next_adj {d : g.Idx} (h : d.val < g.last) : d.val+1 = (g.nextIdx d).val :=
  (min_eq_left h).symm

def land (u : Coin w) (p : Fin n) : g.Idx :=
  let d := g.base p
  if p.val < g.lo d + g.flap d.val u then g.prev d else
    if g.hi d - g.flap (d.val+1) u ≤ p.val then g.nextIdx d else d

def Admits (u : Coin w) (p : Fin n) (d : g.Idx) : Prop :=
  (g.lo d - g.flap d.val u ≤ p.val ∧ p.val < g.lo d) ∨
  (g.lo d + g.flap d.val u ≤ p.val ∧ p.val < g.hi d - g.flap (d.val+1) u) ∨
  (g.hi d ≤ p.val ∧ p.val < g.hi d + g.flap (d.val+1) u)

theorem lands (u : Coin w) (p : Fin n) : g.Admits u p (g.land u p) := by
  have h := g.base_spec p
  unfold land
  dsimp only
  split
  · have hd : 0 < (g.base p).val := by
      by_contra h'
      have : g.flap (g.base p).val u = 0 := by simp [flap,h']
      omega
    have e := g.prev_adj hd
    right; right
    rw [g.consecutive e,e]
    omega
  split
  · have hd : (g.base p).val < g.last := by
      by_contra h'
      have : g.flap ((g.base p).val+1) u = 0 := by
        rw [flap,ite_eq_right (by omega)]
      omega
    have e := g.next_adj hd
    left
    rw [← g.consecutive e,← e]
    omega
  right; left
  omega

theorem disjoint {d e : g.Idx} (u : Coin w) (p : Fin n) (h : d.val < e.val)
    (hd : g.Admits u p d) (he : g.Admits u p e) : False := by
  have ha := g.bounds d
  have hb := g.bounds e
  have sa := g.safe d u
  have sb := g.safe e u
  unfold Admits at hd he
  by_cases h' : d.val + 1 = e.val
  · have eq := g.consecutive h'
    rw [h'] at hd sa
    omega
  have gap := g.separate (d:=d) (e:=e) (by omega)
  have hl := g.flap_bound (d.val+1) u
  have hr := g.flap_bound e.val u
  omega

theorem land_iff (u : Coin w) (p : Fin n) (d : g.Idx) :
    g.land u p = d ↔ g.Admits u p d := by
  constructor
  · rintro rfl
    exact g.lands u p
  intro hd
  rcases lt_trichotomy (g.land u p).val d.val with h|h|h
  · exact False.elim (g.disjoint u p h (g.lands u p) hd)
  · exact Fin.ext h
  · exact False.elim (g.disjoint u p h hd (g.lands u p))

end Strip
end LatinGrid
