import TwoLevels
import EvenTransfer
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

structure Frame (a c r d : Nat) : Prop extends Range a c r where
  four : 4≤c
  len : d+c=r+1
  width : 3*c≤a
  even : a%2=0
  par : c%2=0

theorem Frame.dEven (g : Frame a c r d) : d%2=0 := by
  have := g.eq; have := g.len; have := g.even
  omega

theorem Frame.grid (g : Frame a c r d) : EvenBase.Grid a c (r-1) (d-1) := by
  have := g.eq; have := g.len; have := g.width
  exact ⟨g.four,g.width,g.even,g.par,by omega,by omega⟩

def deck (a d : Nat) := hole d (a-3)
abbrev Row (a c d : Nat) := Front a c (deck a d) 0

theorem Frame.board (g : Frame a c r d) : EvenBase.freeRow a (d-1)=deck a d := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  unfold EvenBase.freeRow deck
  rw [Nat.sub_add_cancel (by omega)]

theorem Frame.drop (g : Frame a c r d) :
    Physical.start a c x ↔ ∃ i, x=4*a-c+i ∧ goodAt a c (triple a) (deck a d) i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  rw [EvenBase.earlyDrop g.grid,g.board,show 3*a+(r-1)=4*a-c by omega]

theorem row0 (a c d : Nat) : Row a c d (deck a d) := whole ..

theorem next (f : Row a c d P) (x : Nat) : Row a c d (cut a c P x) :=
  f.cutAt (Nat.zero_le x)

theorem force (g : Frame a c r d) (f : Row a c d P) (p : T a P i)
    (h : i<a) (e : x<d ∨ a-3≤x) (b : x<a) (u : x≤i) (l : i<x+r) : P x :=
  f.2.2 _ p x e ((g.compare b h).mpr ⟨u,l⟩)

theorem hkeep (h : x<a) (k : y<a) : cut a c P x y ↔ P y ∧ y≠x := by
  exact and_congr_right fun _ => by unfold D; omega

theorem before (l : y<x) : cut a c P x y ↔ P y :=
  and_iff_left (by unfold D; omega)

theorem sameGuard (g : Frame a c r d) (e : x<a-3 ∨ a≤x) :
    triple a (cut a c P x) ↔ triple a P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  unfold triple
  have keep (y) (l : a-3≤y) (k : y<a) : cut a c P x y ↔ P y :=
    and_iff_left (by unfold D; omega)
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega)]

def topEnd (a r : Nat) (P : Board) (j : Nat) :=
  r≤j ∧ j<a ∧ T a P j ∧ ∀ z, j<z → z<a → ¬T a P z

def finalOdd (a r : Nat) (P : Board) :=
  low a r P%2=1 ∧ high a r P%2=1 ∧ ∃ b j, first a r P b ∧ topEnd a r P j ∧
    (bot a P+b+j+r)%2=0
def criterion (a r : Nat) (P : Board) := even a r P ∨ finalOdd a r P

structure Wings (a c r d : Nat) (P : Board) : Prop where
  row : Row a c d P
  size : ∀ x, P x → x<2*a
  missing : ¬(P (a-3) ∧ P (a-2) ∧ P (a-1))
  bound : ∀ i, i<r → T a P i → i<d
  separate : ∀ i, i<r → T a P i → ∀ j, r≤j → j<a → T a P j → i+r≤j

theorem Wings.keep (s : Wings a c r d P) (x : Nat) : Wings a c r d (cut a c P x) :=
  ⟨next s.row _,fun _ p => s.size _ p.1,
   fun h => s.missing ⟨h.1.1,h.2.1.1,h.2.2.1⟩,
   fun i u v => s.bound i u v.1,
   fun i u v j l h p => s.separate i u v.1 j l h p.1⟩

end
end EvenH
