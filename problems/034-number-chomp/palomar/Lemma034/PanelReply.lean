module

public import Lemma034.PanelNet

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def Refutable (S : Pool) (N x : Nat) :=
  ∃ y, safe (apery S x) y ∧ Losing S (Cut S S x y) ∧
      (Clears S N x ∨ Clears S N y) ∧ y<N

theorem reply_m (r : Rail S m N) (a : Atom S x) (e : x≠m)
    (p : Losing S (remove S (apery S m) x)) : Refutable S N x := by
  refine ⟨m,live_atom (atom_m r.g) a.1 (Ne.symm e),?_,.inr r.early,r.limit⟩
  rw [Cut,exchange_moves];exact p

theorem m_loses (r : Rail S m N) (e : ¬Losing S (apery S m)) :
    Refutable S N m := by
  have d := cleared r.g r.early
  apply Classical.byContradiction
  intro b
  apply e
  apply (d.play r.g).mpr
  rintro ⟨i,u,t⟩
  exact b ⟨i,u,t,.inl r.early,d.bd u.1⟩

namespace Net
variable (v : Net S m N D R)
include v

theorem high_opening (c : High S S y) (l : y<N) : Refutable S N y := by
  obtain ⟨x,a,h,b,t⟩ := v.reply _ c l
  have q : High S (apery S x) y := (high_after _ _ _ _).mpr ⟨c,h⟩
  have g := v.rail.g
  refine ⟨x,live_atom a.1 c.1 (fun d => c.2 (d ▸ a.1)),?_,.inr a.2.2.2,a.bounded v.rail⟩
  rw [Cut,exchange_moves]
  apply v.no_save a q
  have d := cleared g a.2.2.2
  obtain ⟨p,u⟩ := v.nonempty b
  have c := v.toPanels.cover u (d.cut g y) (fun i h => t i ⟨h.1.was,h.2⟩)
  have w := (d.cut g y).lost g (show low S (remove S (apery S x) y) m by
    rw [lower_unchanged g d q]; exact (start_record g a).anchor g)
  rw [lower_unchanged g d q] at w
  have even := v.even a
  exact c.flat_below g (v.valid _ _ u).1 ((d.cut g y).cut g m) (by omega)

theorem two_m (a : trigger S m N x) : High S (apery S x) (m+m) := by
  have g := v.rail.g
  have e := a.2.1
  have t := g.least a.1.1
  have p := g.basic
  have l := p.2
  constructor
  · refine ⟨⟨g.add p.1 p.1,?_⟩,by omega⟩
    rintro ⟨y,b,h⟩
    by_cases r : y=0
    · rcases a.1.2 m m p.1 p.1 (by omega) with q|q <;> omega
    have := g.least ⟨b,r⟩
    omega
  intro c
  exact (c.2 m m p.1 p.1 rfl).elim l l

theorem low_opening (a : trigger S m N x) : Refutable S N x := by
  by_cases w : Losing S (remove S (apery S m) x)
  · exact reply_m v.rail a.1 a.2.1 w
  have g := v.rail.g
  have c := v.two_m a
  have t : Tested S m (remove S (apery S x) (m+m)) := by
    unfold Tested
    rw [nested g (apery S x) (show above S m (m+m) from ⟨m,g.basic.1,rfl⟩),
      apery,exchange_moves]
    exact w
  exact ⟨_,c.1,v.no_save a c t,.inl a.2.2.2,(cleared g a.2.2.2).bd c.1.1⟩

end Net

end Chomp.Fence
