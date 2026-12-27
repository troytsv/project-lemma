module

public import Lemma034.WarpData

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
variable {K : Chain.Arena}

def height (n e : Nat) := n+10*e
def amount (n e : Nat) := Yarn.width (height n e)+10
def fuel (n e : Nat) := 100*(4*amount n e+height n e+17)
def unitSize (n e : Nat) := 50*(65536*(cost (fuel n e)+1))

theorem slot_count (D : Grid Z) : D.slots=100*(4*D.length+Z.n+17) := by
  unfold Grid.slots Grid.copies
  omega

theorem exactStep (K : Chain.Arena) : stepSize K=unitSize K.n K.m := by
  unfold stepSize scale radix unitSize fuel
  rw [slot_count];rfl

def polynomial (n e : Nat) :=
  50*(65536*(cost (100*(4*((height n e+2)^2+10)+height n e+17))+1))

theorem upper (K : Chain.Arena) : stepSize K≤polynomial K.n K.m := by
  have b : amount K.n K.m≤(height K.n K.m+2)^2+10 :=
    Nat.add_le_add_right (diagram_width K.net) 10
  rw [exactStep]
  unfold unitSize fuel polynomial cost
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.pow_le_pow_left (by omega) _

theorem parametric (K : Chain.Arena) : 0<stepSize K :=
  (Tine.layout (plan K)).positive

theorem shapeScripts (S : Script D) (v : m%2=0) (wide : 80*scale D≤m) :
    Box.num (3*m) (Exchange.Atom (S.semigroup m)) + D.length = m ∧
    m ≤ Box.num (2*m) (Exchange.PF (S.semigroup m)) + 6*scale D+1 ∧
    Box.num (2*m) (Exchange.PF (S.semigroup m)) < m ∧
    (∀ x, Exchange.Atom (S.semigroup m) x → x<3*m) ∧
    ∀ x, Exchange.PF (S.semigroup m) x → x<2*m := by
  have q := S.base v (S.enough wide)
  obtain ⟨_,_,_,a,b,w,z⟩ := Band.exactData q
  have h := q.pad
  have e : Box.num (3*m) (Exchange.Atom (S.semigroup m))=
      Box.num (2*m+54*scale D+S.lastRow) (Exchange.Atom (S.semigroup m)) :=
    Box.pad (by omega) (fun i hi _ => Box.miss (fun p => Nat.not_lt_of_ge hi (w i p)))
  have t : Box.num (2*m) (Exchange.PF (S.semigroup m))=
      Box.num (m+54*scale D) (Exchange.PF (S.semigroup m)) :=
    Box.pad (by omega) (fun i hi _ => Box.miss (fun p => Nat.not_lt_of_ge hi (z i p)))
  have c : Box.num (54*scale D) (target S.R)=D.length :=
    (Tine.layout S).number.trans S.view.num_tops
  have d : Box.num (54*scale D) (engaged S.R)≤6*scale D :=
    Nat.le_trans (Nat.le_of_eq (Tine.layout S).support)
      (Nat.le_trans (Box.count_le (B:=fun _ => True) (fun _ _ _ => trivial))
        (Nat.le_of_eq (Box.all _)))
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro i g;have := w i g;omega
  intro i g;have := z i g;omega

theorem exactShape (K : Chain.Arena) (m : Nat) (v : m%2=0) (wide : 80*stepSize K≤m) :
    Box.num (3*m) (Exchange.Atom (output K m)) + amount K.n K.m = m ∧
    m ≤ Box.num (2*m) (Exchange.PF (output K m)) + 6*stepSize K+1 ∧
    Box.num (2*m) (Exchange.PF (output K m)) < m ∧
    (∀ x, Exchange.Atom (output K m) x → x<3*m) ∧
    ∀ x, Exchange.PF (output K m) x → x<2*m :=
  shapeScripts (plan K) v wide
end Chomp.Loom
