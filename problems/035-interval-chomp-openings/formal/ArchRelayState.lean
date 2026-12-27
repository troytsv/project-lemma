import ArchCapeDefs
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
def stamp (a k : Nat) (P : Pos) (j s : Nat) : Token :=
  ⟨s, odd (pop P (2*a+j) (2*a+k+1)), odd (pop P (3*a+j) (3*a+k+1)),
    decide (0<pop P (3*a+j) (3*a+k+1))⟩

theorem suffix (a k : Nat) (P : Pos) : stamp a k P (k+1) 3 ∈ v0 := by
  have h (r : Nat) : pop P (r+(k+1)) (r+k+1)=0 := pop0 (by intros;omega)
  unfold stamp
  rw [h,h]
  exact seed

theorem bitParity (b : Bool) (m : Nat) : odd (b.toNat+m) = (odd m ^^ b) := by
  cases b <;> by_cases h:m%2=1 <;> simp [odd,h] <;>omega

theorem bitSeen (b : Bool) (m : Nat) :
    decide (0<b.toNat+m) = (decide (0<m) || b) := by
  cases b <;>simp <;>omega

theorem readStamp (u : i≤k) (f : Act) :
    stamp a k P i (f t (slot a P i)) =
    step f (stamp a k P (i+1) t) (slot a P i) := by
  unfold step stamp slot
  rw [popFront P (by omega : 2*a+i<2*a+k+1), popFront P (by omega : 3*a+i<3*a+k+1),
      ←inkNat,←inkNat,bitParity,bitParity,bitSeen, Nat.add_assoc (2*a) i 1, Nat.add_assoc (3*a) i 1]

theorem legal (s : Size a c k n) (h : Ready a c P) (_u : i≤k) :
    slot a P i ∈ options (stamp a k P (i+1) t) := by
  have :=s.sum;have :=s.offset;have :=s.big
  by_cases z : P (3*a+i)
  · have y:=h.down s (by omega : 2*a≤2*a+i) z (by unfold D;omega)
    rw [slotBoth.mpr ⟨z,y⟩]
    unfold options;split <;>simp
  by_cases e : P (2*a+i)
  · rw [slotLit.mpr ⟨z,e⟩]
    unfold options;split <;>simp
  have q : pop P (3*a+(i+1)) (3*a+k+1)=0 := by
    apply pop0
    intro x v w p
    exact e (h.down s (by omega) p (by unfold D;omega))
  rw [slotDark.mpr ⟨z,e⟩]
  simp [options,stamp,q]

theorem descend {f : Act} {v w : Pool} (r : Flows f v w)
    (s : Size a c k n) (h : Ready a c P) (u : i≤k) (p : stamp a k P (i+1) t ∈ v) :
    stamp a k P i (f t (slot a P i)) ∈ w := by
  rw [readStamp u]
  exact r _ p _ (legal s h u)

structure Base (a c k n : Nat) (P : Pos)  : Prop extends Ready a c P where
  bound : ∀ x, P x → x≤3*a+k
  one : P (2*a+1)
  ends : P (2*a+k+n) ↔ P (2*a)
  block : ∀ i, 2≤i → i<n → P (2*a+k+i)
  linked : P (3*a) → P (3*a+1)
  below : pop P (2*a) (3*a)%2=0
  above : pop P (3*a) (4*a)%2=0

theorem beyond (s : Size a c k n) (h : Base a c k n P) :
    pop P (3*a+2) (4*a) = pop P (3*a+2) (3*a+k+1) := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  rw [Rim.popAdd P (by omega : 3*a+2≤3*a+k+1) (by omega : 3*a+k+1≤4*a),
    pop0 (P:=P) (l:=3*a+k+1) (r:=4*a) (by intro z l _ p;have :=h.bound z p;omega),
    Nat.add_zero]
end Relay
end
end Current.Wide.Arch

