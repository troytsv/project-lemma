module

public import Lemma034.PanelPop

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def ended (S : Pool) (m : Nat) (U : Pool) := ∀ i, ¬special S m U i

theorem even_finish (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (l : num N (low S U)%2=0) (a : num N (High S U)%2=0)
    (u : ended S m U) : Losing S U := by
  apply (one_layer g d (atom_m g) _ r).mpr ⟨l,a⟩
  exact fun i w h => Classical.byContradiction fun t => u i ⟨⟨w,h⟩,t⟩

def stage (S : Pool) (m : Nat) (U : Pool) (R : Bool → Pool) (l : List Nat) :=
  l.length=0 ∨ l.length=2 ∧ boundedBy S m U R false

theorem stage.next (u : stage S m U R l) (x : Nat) : stage S m (remove S U x) R l :=
  u.imp id (fun a => ⟨a.1,a.2.next _⟩)

structure Good (S : Pool) (m N x t : Nat) (R : Bool → Pool)
    (l : List Nat) (H U : Pool) : Prop where
  data : Record S m N x l H U
  weight : num N H+num N (special S m U)≤t+1
  small : stage S m U R l
  base : num N (low S U)%2=0
  tops : num N (High S U)%2=0
  test : Tested S m U

def Kept (S : Pool) (m N x t : Nat) (R : Bool → Pool) (U : Pool) :=
  Losing S U ∨ ∃ l H, Good S m N x t R l H U

theorem lower_step (v : Panels S m N D R) (u : Robust S m N t D)
    (w : Good S m N x t R l H U)
    (a : low S U y) (ne : y≠m) :
    ∃ p, safe (remove S U y) p ∧ Kept S m N x t R (Cut S U y p) := by
  have g := v.rail.g
  have q := w.data.valid
  have h := w.weight
  have r := w.data.push g a.1 ne
  have lm : (y::l).length≤3 := by
    have k := w.small
    unfold stage at k
    rw [List.length_cons]
    omega
  let b := decide (l.length=2)
  obtain ⟨p,d,e,c⟩ := r.match_panel v u lm (by omega) b
  refine ⟨p,⟨e.2,e.1.1.2⟩,?_⟩
  have a' := r.push g e.1 (v.valid _ _ d).2
  have d1 := q.lost g a
  have d2 := r.valid.lost g e
  have cnt := w.base
  have low : num N (Fan.low S (Cut S U y p))%2=0 := by unfold Cut;omega
  have z : boundedBy S m (Cut S U y p) R b := v.limited d r.valid
  rcases w.small with init|⟨last,o⟩
  · have b0 : b=false := by simp [b,init]
    rw [b0] at z
    right
    refine ⟨_,_,a',?_,.inr ⟨by simp [init],z⟩,low,c,
      v.cone a'.valid (a'.anchor g) low z⟩
    have := dec (m:=m) q y
    have := dec (m:=m) r.valid p
    unfold Cut
    omega
  have b1 : b=true := by simp [b,last]
  rw [b1] at z
  left
  exact even_finish g a'.valid (shallow g a'.valid v.cap) low c
    (fun i h => v.disjoint false i (((o.next y).next p) i h) (z i h))

end Chomp.Fence
