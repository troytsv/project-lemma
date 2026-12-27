module

public import Lemma034.PanelTransfer

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
def underTop (S A : Pool) (p : Nat) := ∃ i, A i ∧ above S p i

def support (S A : Pool) (p : Nat) := Atom S p ∧ underTop S A p

def Shared (S A : Pool) := ∃ p, Atom S p ∧ ∀ i, A i → above S p i

def apart (A B : Pool) := ∀ i, A i → ¬B i

def Both (S U A B : Pool) := ∀ i, High S U i ↔ A i ∨ B i

def loc (S U A : Pool) := ∀ i, A i → High S U i

def onOne (A : Pool) := ∃ i, A i ∧ ∀ j, A j → j=i

def un (A B : Pool) : Pool := fun i => A i ∨ B i

theorem apart.symm (w : apart A B) : apart B A := fun _ c d => w _ d c
theorem zcount (N : Nat) (e : ∀ i, ¬A i) : num N A=0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,_,b⟩ := Fan.nonempty h
  exact e _ b

theorem nocut (h : ¬underTop S A x) : remove S A x=A := by
  funext i
  exact propext ⟨And.left,fun a => ⟨a,fun b => h ⟨i,a,b⟩⟩⟩

theorem shared_cut (s : Shared S A) (x : Nat) : Shared S (remove S A x) := by
  obtain ⟨y,r,h⟩ := s
  exact ⟨y,r,fun i w => h i w.1⟩

theorem upper_loc (v : loc S U A) (x : Nat) : loc S (remove S U x) (remove S A x) :=
  fun i w => (high_after S U x i).mpr ⟨v i w.1,w.2⟩

theorem visible (d : Down S U N) (v : loc S U A) (h : support S A x) :
    low S U x := by
  obtain ⟨i,a,b⟩ := h.2
  exact ⟨h.1,d.pred h.1.1.1 (v _ a).1.1 b⟩

theorem target_move (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (v : loc S U A) (a : A x) :
    num N A=num N (remove S A x)+1 := by
  have u := v x a
  apply take_one (d.bd u.1.1) a
  exact fun i _ => ⟨fun e => ⟨e.1,fun t => e.2 (t ▸ refl g x)⟩,
    fun w => ⟨w.1,fun z => w.2 (r _ _ u (v i w.1) z).symm⟩⟩

theorem alt (q : apart (support S A) (support S B)) (a : support S A x) :
    remove S B x=B := nocut fun h => q _ a ⟨a.1,h⟩

theorem top_alt (u : loc S U A) (v : loc S U B) (r : Row S U)
    (w : apart A B) (a : A x) : remove S B x=B := by
  apply nocut
  rintro ⟨i,b,f⟩
  exact w _ a ((r _ _ (u x a) (v _ b) f).symm ▸ b)

structure Split (S U A B : Pool) (N : Nat) : Prop where
  d : Down S U N
  row : Row S U
  both : Both S U A B
  sides : apart A B
  left : Shared S A
  right : Shared S B
  bare : apart (support S A) (support S B)

namespace Split
variable (v : Split S U A B N)
include v

theorem flip : Split S U B A N :=
  ⟨v.d,v.row,fun i => (v.both i).trans or_comm,v.sides.symm,v.right,v.left,v.bare.symm⟩

theorem lo : loc S U A := fun i a => (v.both i).mpr (.inl a)
theorem ro : loc S U B := fun i b => (v.both i).mpr (.inr b)

theorem cut (g : Numerical S m) (x : Nat) :
    Split S (remove S U x) (remove S A x) (remove S B x) N := by
  refine ⟨v.d.cut g _,v.row.cut _,?_,fun i a b => v.sides i a.1 b.1,
    shared_cut v.left _,shared_cut v.right _,?_⟩
  · intro i
    rw [high_after,v.both]
    exact or_and_right
  rintro p ⟨a,i,c,u⟩ ⟨b,j,e,t⟩
  exact v.bare p ⟨a,i,c.1,u⟩ ⟨b,j,e.1,t⟩

theorem cutL (g : Numerical S m) (a : support S A x) :
    Split S (remove S U x) (remove S A x) B N := by
  have w := v.cut g x
  rwa [alt v.bare a] at w

theorem topL (g : Numerical S m) (a : A x) :
    Split S (remove S U x) (remove S A x) B N := by
  have w := v.cut g x
  rwa [top_alt v.lo v.ro v.row v.sides a] at w

end Split

end Chomp.Garden
