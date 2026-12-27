import ArchTideVary
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
structure Shelf (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  bound : ∀ y, P y → y+1<4*a ∨ 4*a+k≤y ∧ y+1<5*a
  row : ∀ y, 2*a≤y → y+1<3*a → P y
  hole : ¬P (3*a-1)
  start : ∀ y, 3*a≤y → y<3*a+n → P y

structure Deep (a c k n : Nat) (P : Pos) : Prop extends Shelf a c k n P where
  allQ : ∀ y, 3*a≤y → y≤3*a+k+1 → P y
  odd : pop P (3*a) (4*a)%2=1

def tips (a k : Nat) (P : Pos) := pop P (4*a+k) (5*a-1)

theorem Shelf.deep (s : Size a c k n) (h : Shelf a c k n P)
    (q : pop P (3*a) (4*a)%2=1) (u : tips a k P%2=0) (t : tips a k P≠0) :
    Deep a c k n P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  obtain ⟨x,l,r,p⟩:=popPoint t
  obtain ⟨y,f,g,w,j⟩:=popOther l r p u
  obtain ⟨z,l₁,r₁,e⟩:∃ z,4*a+k<z ∧ z<5*a-1 ∧ P z:=by
    by_cases d:4*a+k<x
    · exact ⟨x,d,r,p⟩
    exact ⟨y,by omega,g,w⟩
  refine ⟨h,?_,q⟩
  intro i b d
  by_cases m:i<3*a+n
  · exact h.start i b m
  exact h.toReady.down s (by omega) e (by unfold D;omega)

theorem Shelf.pier (s : Size a c k n) (h : Shelf a c k n P)
    (l : ∀ y, P y → y+1<4*a) : Pier a c k n P := by
  have :=s.big;have :=s.wide
  refine ⟨h.toReady,l,h.row,h.hole,h.start _ (by omega) (by omega),
    h.start _ (by omega) (by omega),Nat.pos_of_ne_zero fun z=>?_⟩
  exact Rim.popVoid z (by omega : 3*a+(n-2)≤3*a+(n-1)) (by omega)
    (h.start _ (by omega) (by omega))

theorem Shelf.under (s : Size a c k n) (v : Portable a c k n) (h : Shelf a c k n P)
    (q : pop P (3*a) (4*a)%2=1) (p : P x)
    (j : x≤2*a+k ∨ 3*a+(n-1)≤x ∧ x≤3*a+k) : Play a c off true (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  let Q : Pos:=fun y=>P y ∧ y<4*a
  have d:Shelf a c k n Q:=by
    refine ⟨⟨⟨fun i t=>h.ok.1 _ t.1,?_⟩,fun i l r=>⟨h.gen _ l r,by omega⟩⟩,
      fun i t=>h.bound _ t.1,fun i l r=>⟨h.row _ l r,by omega⟩,
      fun t=>h.hole t.1,fun i l r=>⟨h.start _ l r,by omega⟩⟩
    intro i t m g u w;exact ⟨h.ok.2 _ t.1 m g u w,Nat.lt_of_le_of_lt u t.2⟩
  have u : cut a c P x=cut a c Q x := by
    funext y;apply propext;constructor
    · intro t;refine ⟨⟨t.1,?_⟩,t.2⟩
      have :=h.bound _ t.1
      exact Nat.lt_of_not_ge fun e=>t.2 (by unfold D;omega)
    exact fun t=>⟨t.1.1,t.2⟩
  rw [u]
  have b:=d.pier s (by intro y t;have :=t.2;have :=h.bound _ t.1;omega)
  have r:pop Q (3*a) (4*a)%2=1:=by
    rw [popEq (Q:=P) (fun _ _ d=>and_iff_left d),q]
  cases b.loss s v r with
  | all _ t=>exact t _ ⟨p,by omega⟩
#print axioms Shelf.deep
#print axioms Shelf.under
end Tide
end
end Current.Wide.Arch

