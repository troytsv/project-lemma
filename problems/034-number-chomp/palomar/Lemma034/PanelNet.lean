module

public import Lemma034.PanelJoint

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

theorem cells (g : Numerical S m) (a : safe S x) (h : Clears S N x)
    (z : Tail S N) :
    num N (safe (apery S x))+1=x := by
  have e := safe_count g z a
  have eq : num (x+N+1) (safe (apery S x))=num N (safe (apery S x)) := by
    apply pad (by omega)
    exact fun i b _ => Box.miss (fun u => u.1.2 (h i b))
  rwa [eq] at e

theorem quota (g : Numerical S m) (a : Atom S x) (u : x<N) :
    num N (Atom S)=num N (low S (apery S x))+1 :=
  take_one u a (fun _ _ =>
    ⟨fun h => ⟨h.1,fun e => h.2.2 (e.symm ▸ refl g _)⟩,
    fun h => ⟨h.1,(live_atom h.1 a.1 h.2).1⟩⟩)

theorem special_le (d : Down S U N) :
    num N (special S m U) ≤ num N (High S (apery S m)) := by
  apply Box.inject (fun i j => i=j)
  · exact fun i v t => ⟨i,v,t.in_x d,rfl⟩
  intro j _ _ i _ _ a k _ _ b
  exact a.trans b.symm

noncomputable def targetCount (S : Pool) (m N : Nat) := num N (High S (apery S m))

structure Net (S : Pool) (m N : Nat) (D R : Bool → Pool) : Prop extends Panels S m N D R where
  atoms : num N (Atom S)%2=1
  tough : Robust S m N (targetCount S m N) D
  reply : ∀ y, High S S y → y<N → ∃ x, trigger S m N x ∧ ¬above S x y ∧
      ∃ b, ∀ i, ¬side S m (apery S x) R b i

namespace Net
variable (v : Net S m N D R)
include v

theorem even (a : trigger S m N x) :
    num N (low S (apery S x))%2=0 := by
  have := quota v.rail.g a.1 (a.bounded v.rail)
  have := v.atoms
  omega

theorem no_save (a : trigger S m N x)
    (c : High S (apery S x) y) (f : Tested S m (remove S (apery S x) y)) :
    Losing S (remove S (apery S x) y) := by
  have g := v.rail.g
  have d := start_record g a
  have r := shallow g d.valid v.cap
  have e := v.even a
  apply joint v.toPanels v.tough (x:=x) (H:=tick S m none y) (l:=[])
  refine ⟨d.pop g r c,?_,.inl rfl,?_,?_,f⟩
  · have lim := tick_limit S m N none y
    have b := special_le (m:=m) (d.valid.cut g y)
    have q : num N none=0 := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,_,h⟩ := Fan.nonempty bad
      exact h
    unfold targetCount
    omega
  · rwa [lower_unchanged g d.valid c]
  have e0 := cells g a.1.1 a.2.2.2
    (fun i l => (positive g g.basic (v.rail.early _ (by omega))).1)
  have := a.2.2.1
  have := partition S (apery S x) N
  have := upper_lost g d.valid r c
  omega

end Net

end Chomp.Fence
