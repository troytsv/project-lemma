import ArchQuayHigh
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
variable {d : Bool}

theorem blankEnd {w : Nat → Slot} (r : Nat)
    (g : ∀ i, n<i → i≤n+(0+2*r) → w i=lit) : outside n w r 3=3 := by
  induction r with
  | zero => rw [outside];decide +kernel
  | succ r ih =>
    rw [outside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      show shrink lit lit 3=3 by decide +kernel]
    exact ih fun i l v=>g _ l (by omega)

theorem HighRow.loss (s : Size a c k n) (v : Portable a c k n) (h : HighRow a c k n P d) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine v h.toReady (fun y p=>Nat.le_of_lt (h.cap y p)) ?_
  intro r m f g
  have z (i) (l : n<i) (u : i≤n+(0+2*r)) : slot a P i=lit := by
    refine slotLit.mpr ⟨?_,(h.Drow _ (by omega) (by omega)).mpr (by omega)⟩
    intro p;have :=(h.Qrow _ (by omega) (by omega)).mp p;omega
  rw [blankEnd r z,header,
    jointH s h (i:=3+2*m+4) (by omega) (by omega),jointH s h (i:=3+2*m+3) (by omega) (by omega),
    jointH s h (i:=3+2*m+2) (by omega) (by omega),jointH s h (i:=3+2*m+1) (by omega) (by omega)]
  apply coreH s h (by omega)
  have y : tailOdd a k P (3+2*m+4+1)=false := by
    unfold tailOdd;rw [pop0 (by intro x q e;omega)];rfl
  rw [toggleH s (by omega : 3+2*m+1≤n),toggleH s (by omega : 3+2*m+2≤n),
      toggleH s (by omega : 3+2*m+3≤n),toggleH s (by omega : 3+2*m+4≤n),y,Bool.false_xor]
  exact firstH _ _ _ _

structure Tips (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  limit : ∀ y, P y → y≤4*a+1
  Drow : ∀ y, 2*a≤y → y<3*a → (P y ↔ y≠2*a+2)
  Qrow : ∀ y, 3*a≤y → y<3*a+k+3 → (P y ↔ y<3*a+2)
  za : P (4*a)
  zb : P (4*a+1)
  parity : pop P (3*a+k+3) (4*a)%2=0

theorem Tips.project (s : Size a c k n) (h : Tips a c k n P) :
    HighRow a c k n (bare a P) true := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨⟨⟨fun x p=>h.ok.1 x p.1,?_⟩,fun x u v=>⟨h.gen _ u v,by omega⟩⟩,fun _ p=>p.2,?_,?_,?_⟩
  · intro y p x u l q;exact ⟨h.ok.2 y p.1 x u l q,Nat.lt_of_le_of_lt l p.2⟩
  · intro y l u;rw [bare,h.Drow _ l u,and_iff_left (by omega)]
  · intro y l u;rw [bare,h.Qrow _ l u,and_iff_left (by omega),and_iff_left rfl]
  rw [popEq (P:=bare a P) (Q:=P) (r:=4*a) (fun _ _ d=>and_iff_left d),h.parity]

theorem restrictLow (s : Size a c k n) (v : Portable a c k n) (h : Tips a c k n P)
    (q : x≤2*a ∨ 2*a+n+2≤x ∧ x≤3*a) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have u : cut a c P x=cut a c (bare a P) x := by
    funext y;apply propext;constructor
    · intro e;refine ⟨⟨e.1,?_⟩,e.2⟩
      have :=h.limit y e.1
      exact Nat.lt_of_not_ge fun w=>e.2 (by unfold D;omega)
    exact fun e=>⟨e.1.1,e.2⟩
  rw [u]
  cases (h.project s).loss s v with
  | all _ t => exact t _ ⟨p,by omega⟩
#print axioms HighRow.loss
#print axioms restrictLow
end Quay
end
end Current.Wide.Arch

