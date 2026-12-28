module

public import Lemma040.IXMove
public import Lemma040.PSMain
public import Lemma040.PTResult
public import Lemma040.GLResult
public import Lemma040.TetraExit

@[expose] public section

namespace Capacity16.IntegerExit
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The large-side price disjunction and three exclusions on either side.
    The pairs are written in capacity, population order. -/
def Conclusion (k v : Nat) : Prop :=
  (24*k ≤ 7*v →
    let a := (4*k-v)/3
    5*v ≤ 15*k+12*a ∨ 4*v ≤ 13*k+4*a ∨ (7*v = 24*k ∧ 21 ∣ k)) ∧
  ¬ (k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137)

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

theorem first (price : 5*v ≤ 15*k + 12*((4*k-v)/3)) : Conclusion k v :=
  ⟨fun _ => .inl price, by omega⟩

/-- The same normalized family supplies the common price and the two small tests. -/
theorem second {r : Nat} (pos : 0 < k) (n : Pencil7.Normal k v r A w)
    (tri : r = 0 → Pencil7.Branch.Triangle A) : Conclusion k v := by
  obtain ⟨le,div,large⟩ := Pencil7.Pay.common n pos
  have small := Pencil7.Branch.small n tri
  refine ⟨fun ge => .inr (.inr ⟨le.antisymm ge, div (le.antisymm ge)⟩), ?_⟩
  rintro (a | b | c)
  · exact small (.inl ⟨a.2,a.1⟩)
  · exact small (.inr ⟨b.2,b.1⟩)
  · exact large ⟨c.2,c.1⟩

/-- At 82/24 and 137/40 the grid price ties, so the equality clause is needed. -/
theorem third (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = Grid.grid7) : Conclusion k v := by
  obtain ⟨price,eq⟩ := Grid.grid h k3 large g
  refine ⟨fun _ => .inr (.inl price), ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact (by decide : ¬ (4*65 ≤ 13*19 + 4*((4*19-65)/3))) price
  · obtain ⟨s,ks,_⟩ := eq (by decide)
    exact (by decide : ¬ (16 ∣ (24 : Nat))) ⟨s,ks⟩
  · obtain ⟨s,ks,_⟩ := eq (by decide)
    exact (by decide : ¬ (16 ∣ (40 : Nat))) ⟨s,ks⟩

theorem fourth (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = Tetra.seven) : Conclusion k v := by
  refine ⟨fun ge => False.elim ((Tetra.upper k v A w k3 large h g).not_ge ge), ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact Tetra.no65 A w h g
  · exact Tetra.no82 A w h g
  · exact Tetra.no137 A w h g

/-- No constancy or vanishing of weights off the support is assumed.
    The only external case inputs are the price for eight and triangle preparation. -/
theorem answer (eight : Eight) (prepare : Prepare)
    (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (forms : Heavy16.Certificate.Forms A) : Conclusion k v := by
  obtain ⟨f,fix,kind⟩ := forms
  obtain ⟨hw,_,_,eq⟩ := transport h f fix
  rw [← eq] at kind
  have pos : 0 < k := by omega
  obtain ⟨seven,grid,special⟩ := presentations
  rcases kind with sub | a | b | c
  · exact first (eight hw pos large sub)
  · obtain ⟨r,B,u,n,tri⟩ := prepare hw (fun _ s => hw.min_four k3 large s) (a.trans seven)
    exact second pos n tri
  · exact third hw k3 large (b.trans grid)
  · exact fourth hw k3 large (c.trans special)

end Capacity16.IntegerExit
