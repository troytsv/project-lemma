module

public import Lemma034.PanelTest

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def outstanding (S : Pool) (m x : Nat) (l : List Nat) (H : Pool) : Pool :=
  fun i => spill S m S i ∧ ¬above S x i ∧ (∀ j ∈ l, ¬above S j i) ∧ ¬H i

def rest (S : Pool) (m x : Nat) (l : List Nat) (H : Pool) (p : Nat) : Pool :=
  fun i => outstanding S m x l H i ∧ ¬above S p i

def sideMoves (S : Pool) (m : Nat) (l : List Nat) :=
  ∀ y ∈ l, Atom S y ∧ y≠m

def Robust (S : Pool) (m N t : Nat) (D : Bool → Pool) :=
  ∀ x, trigger S m N x → ∀ l, sideMoves S m l → l.length≤3 →
    ∀ H, num N H≤t+1 → ∀ (b : Bool) r, r<2 →
      ∃ p, D b p ∧ p≠x ∧ p∉l ∧ num N (rest S m x l H p)%2=r

structure Record (S : Pool) (m N x : Nat) (l : List Nat) (H U : Pool) : Prop where
  label : trigger S m N x
  valid : Down S U N
  moves : sideMoves S m l
  lows : ∀ p, Atom S p → (U p ↔ p≠x ∧ p∉l)
  highs : ∀ i, spill S m U i ↔ outstanding S m x l H i

def none : Pool := fun _ => False

def tag (H : Pool) (x : Nat) : Pool := fun i => i=x ∨ H i

theorem tag_le (H : Pool) (x N : Nat) : num N (tag H x)≤num N H+1 := by
  apply Nat.le_trans (union_le (A:=tag H x) (B:=H) (C:=fun i => i=x)
    (fun _ _ u => Or.symm u))
  apply Nat.add_le_add_left
  by_cases v : x<N
  · exact Nat.le_of_eq (single (U:=fun i => i=x) v rfl (fun _ _ u => u))
  have e : num N (fun i => i=x)=0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,p,r⟩ := Fan.nonempty h
    omega
  omega

theorem start_record (g : Numerical S m) (u : trigger S m N x) :
    Record S m N x [] none (apery S x) := by
  refine ⟨u,cleared g u.2.2.2,fun _ v => (List.not_mem_nil v).elim,?_,?_⟩
  · intro i a
    exact ⟨fun v => ⟨fun t => v.2 (t ▸ refl g x),List.not_mem_nil⟩,
      fun t => (live_atom a u.1.1 t.1).1⟩
  intro i
  rw [spill,apery,high_after]
  exact ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2,fun _ q => (List.not_mem_nil q).elim,id⟩,
    fun a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩⟩

namespace Record
variable (w : Record S m N x l H U)
include w

theorem anchor (g : Numerical S m) : low S U m := by
  have a := atom_m g
  exact ⟨a,(w.lows m a).mpr ⟨Ne.symm w.label.2.1,fun q => (w.moves _ q).2 rfl⟩⟩

theorem push (g : Numerical S m) (u : Atom S y) (e : y≠m) :
    Record S m N x (y::l) H (remove S U y) := by
  refine ⟨w.label,w.valid.cut g y,?_,?_,?_⟩
  · intro i q
    rcases List.mem_cons.mp q with rfl|t
    · exact ⟨u,e⟩
    exact w.moves _ t
  · intro p a
    have t : low S U p ↔ p≠x ∧ p∉l := (and_iff_right a).trans (w.lows p a)
    have z := low_cut g u.1 U p
    rw [t,low,and_iff_right a] at z
    rw [List.mem_cons,not_or]
    exact z.trans ⟨fun q => ⟨q.1.1,q.2,q.1.2⟩,fun q => ⟨⟨q.1,q.2.2⟩,q.2.1⟩⟩
  intro i
  have a : spill S m (remove S U y) i ↔ spill S m U i ∧ ¬above S y i := by
    rw [spill,high_after]
    exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  rw [a,w.highs]
  simp only [outstanding,List.forall_mem_cons]
  exact ⟨fun t => ⟨t.1.1,t.1.2.1,⟨t.2,t.1.2.2.1⟩,t.1.2.2.2⟩,
    fun t => ⟨⟨t.1,t.2.1,t.2.2.1.2,t.2.2.2⟩,t.2.2.1.1⟩⟩

end Record

end Chomp.Fence
