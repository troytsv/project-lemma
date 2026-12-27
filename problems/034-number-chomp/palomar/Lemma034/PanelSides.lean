module

public import Lemma034.PanelBasis

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def side (S : Pool) (m : Nat) (U : Pool) (R : Bool → Pool) (b : Bool) (i : Nat) :=
  special S m U i ∧ R b i

def boundedBy (S : Pool) (m : Nat) (U : Pool) (R : Bool → Pool) (b : Bool) :=
  ∀ i, special S m U i → R b i

structure Panels (S : Pool) (m N : Nat) (D R : Bool → Pool) : Prop where
  rail : Rail S m N
  cap : N≤3*m
  disjoint : ∀ b i, R b i → ¬R (!b) i
  nonempty : ∀ b, ∃ p, D b p
  valid : ∀ b p, D b p → Atom S p ∧ p≠m
  miss : ∀ b p, D b p → ∀ i, special S m S i → (¬above S p i ↔ R b i)

theorem special.was (a : special S m (remove S U x) i) :
    special S m U i := ⟨((high_after _ _ _ _).mp a.1).1,a.2⟩

theorem special.orig (a : special S m U i) (d : Down S U N) :
    special S m S i := ⟨⟨⟨d.sub a.1.1.1,a.1.1.2⟩,a.1.2⟩,a.2⟩

theorem special.in_x (a : special S m U i) (d : Down S U N) :
    High S (apery S m) i :=
  (high_after _ _ _ _).mpr ⟨(a.orig d).1,a.2⟩

theorem boundedBy.next (u : boundedBy S m U R b) (x : Nat) :
    boundedBy S m (remove S U x) R b := fun _ c => u _ c.was

namespace Panels
variable (v : Panels S m N D R)
include v

theorem hit (p0 : D b p) (d : Down S U N) (i : Nat) :
    special S m (remove S U p) i ↔ side S m U R b i := by
  constructor
  · exact fun t => ⟨t.was,(v.miss _ _ p0 _ (t.was.orig d)).mp t.1.1.1.2⟩
  rintro ⟨t,a⟩
  exact ⟨(high_after _ _ _ _).mpr ⟨t.1,(v.miss _ _ p0 _ (t.orig d)).mpr a⟩,t.2⟩

theorem limited (p0 : D b p) (d : Down S U N) :
    boundedBy S m (remove S U p) R b := fun i t => ((v.hit p0 d i).mp t).2

theorem cover (p0 : D b p) (d : Down S U N)
    (a : ∀ i, ¬side S m U R b i) :
    Over S (remove S U m) p := by
  intro i u w
  have e := (high_after S U m i).mp ⟨u,w⟩
  exact Classical.byContradiction fun e' =>
    a i ⟨e,(v.miss b p p0 i (special.orig e d)).mp e'⟩

theorem after_panel (d : Down S U N) (p0 : D b p) (i : Nat) :
    High S (Cut S U m p) i ↔ side S m U R b i := by
  change High S (remove S (remove S U m) p) i ↔ _
  rw [exchange_moves,high_after]
  exact v.hit p0 d i

end Panels

end Chomp.Fence
