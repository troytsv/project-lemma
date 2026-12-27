import EightJetEndBase
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}
def stop (a:Nat) (P:Board) (x:Nat) := ¬goodAt a 8 (trigger a) P x
def together (a:Nat) (P:Board) (x y:Nat) := stop a P x ∧ stop a P y
theorem punch (l:P x) (r:P y) (s:¬D a 8 x y) (t:¬D a 8 y x)
    (q:Loss a 8 (trigger a) (duo a 8 P x y)) : together a P x y := by
  have e:duo a 8 P x y=duo a 8 P y x:=by
    funext z;apply propext;unfold duo cut;exact and_right_comm
  exact ⟨fun b=>(recursion.mp b.2).2 ⟨_,⟨r,s⟩,q⟩,
    fun b=>(recursion.mp b.2).2 ⟨_,⟨l,t⟩,by change Loss _ _ _ (duo a 8 P y x);rwa [←e]⟩⟩

def arc (i j:Nat) :=
  (i==5 && decide (32≤j ∧ j≤38)) ||
  (i==6 && (j==14 || j==16 || j==18)) ||
  (i==7 && j==19) || (i==8 && j==16) || (i==9 && j==19) || (i==10 && j==18)
def buckle (f:Bool) (i j:Nat) :=
  (i==15 && (if f then j==32 else j==39)) ||
  (i==17 && ((decide (27≤j ∧ j≤30)) || j==39))

def gateKey (f:Bool) (i j:Nat) :=
  move (move (origin f) i) j ||| (if f ∧ j=39 then 2^39 else 0)
theorem gateBits : ∀ f:Bool,∀ i j:Fin 40,buckle f i.val j.val →
    (gateKey f i.val j.val).testBit 26 ∧ (gateKey f i.val j.val).testBit 40 ∧
    ((gateKey f i.val j.val).testBit 39 ↔ (f=true ↔ j.val=39)) := by decide +kernel

theorem rootsOK : ∀ f:Bool,∀ i j:Fin 40, (arc i.val j.val || buckle f i.val j.val) →
    gateKey f i.val j.val ∈ roots := by decide +kernel

theorem onList (f:Bool) (h:i<40) (r:j<40) (l:arc i j ∨ buckle f i j) :
    Known registry total (gateKey f i j) :=
  atRoot _ (rootsOK f ⟨i,h⟩ ⟨j,r⟩ (by rw [Bool.or_eq_true];exact l))

theorem warmStop (b:Base a P f) (h:i<5 ∨ i=11 ∨ i=12 ∨ i=13) : stop a P (pos a i) :=
  fun q=>(recursion.mp q.2).1 (b.warm h)

end
end Interval.Eight.Jet.End
