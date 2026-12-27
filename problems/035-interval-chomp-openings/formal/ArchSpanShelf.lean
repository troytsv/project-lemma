import ArchSpanCrownAll
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def endZ (a k : Nat) := lo a k+3*a-1
def zCount (a k : Nat) (P : Pos) := pop P (lo a k+2*a) (endZ a k)
def seat (a k i : Nat) (P : Pos) :=
  ∀ y, lo a k≤y → y<lo a k+a → (P y ↔ y≠i)

def Inner (a k : Nat) (P : Pos) :=
  (∀ y, y<lo a k+2*a → P y → y≤lo a k+a+k) ∧
  (∀ y, lo a k+2*a≤y → P y → y≤lo a k+2*a+k) ∧
  (P (lo a k+2*a) → ∀ i, hi a+a≤i → i<endY a k → ¬P i)

def Outer (a k i : Nat) (P : Pos) :=
  (∀ y, lo a k+2*a≤y → P y → hi a+2*a≤y ∧ P (hi a+a)) ∧
  (P (lo a k+3*a-2) → i+1=lo a k+a ∧ ∀ j, hi a+a≤j → j<endY a k → P j)

structure Shelf (a c k i : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  inU : hi a<i ∧ i<lo a k+a
  lower : seat a k i P
  fullW : ∀ j, lo a k+a≤j → j<hi a+a → P j
  balance : high a k P%2=0
  noY : ¬P (endY a k)
  pair : zCount a k P%2=0
  bound : ∀ y, P y → y<endZ a k
  sides : Inner a k P ∨ Outer a k i P

theorem Shelf.stats (s : Data a c k n) (h : Shelf a c k i P) :
    left a k P%2=1 ∧ v a k P%2=0 ∧ mid a k P=k ∧ w a k P=n-1 ∧ P (hi a) := by
  have :=s.ranges;have :=h.inU
  have e:P (hi a):=(h.lower _ (by omega) (by omega)).mpr (by omega)
  have r:v a k P=n-1:=by
    unfold v;rw [popfull (fun j l d=>(h.lower _ l (by omega)).mpr (by omega))];omega
  have d:mid a k P+1=lo a k+a-(hi a+1):=cutCount (Nat.le_refl _) (Nat.le_refl _)
    h.inU.1 h.inU.2 (fun j l d=>by rw [h.lower _ (by omega) d];omega)
  have g:w a k P=n-1:=by unfold w;rw [popfull h.fullW];omega
  unfold left;rw [bit1 e];exact ⟨by omega,by omega,by omega,g,e⟩

theorem Shelf.zPair (s : Data a c k n) (h : Shelf a c k i P)
    (l : lo a k+2*a≤x) (p : P x) (ih : Again a c (Shelf a c k i) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨y,r,d,q,e⟩:=popOther l (h.bound _ p) p h.pair
  have b:endZ a k≤lo a k+2*a+a:=by unfold endZ;omega
  have m:=h.bound _ p
  have u:cut a c P x y:=⟨q,by unfold D;omega⟩
  have f:=drop2 l m r d b p u
  have same (z) (t:z<lo a k+2*a) : duo a c P x y z ↔ P z := below2 (by omega) (by omega)
  apply retaliate u;apply ih _ _ p
  refine ⟨shared2 s h.toRoom (by omega) (by omega),h.inU,?_,?_,?_,fun z=>h.noY z.1.1,?_,
    fun _ z=>h.bound _ z.1.1,?_⟩
  · intro j t v;rw [same _ (by omega)];exact h.lower _ t v
  · intro j t v;exact (same _ (by omega)).mpr (h.fullW _ t v)
  · unfold high;rw [keep2 (by unfold endY;omega) (by unfold endY;omega)];exact h.balance
  · have :=h.pair;unfold zCount at *;omega
  rcases h.sides with ⟨g,j,k₀⟩|⟨v,t⟩
  · exact .inl ⟨fun _ r p=>g _ r p.1.1,fun _ l p=>j _ l p.1.1,
      fun p _ l r q=>k₀ p.1.1 _ l r q.1.1⟩
  refine .inr ⟨?_,?_⟩
  · intro z l p;obtain ⟨g,j⟩:=v z l p.1.1;exact ⟨g,(same _ (by omega)).mpr j⟩
  intro p;obtain ⟨g,j⟩:=t p.1.1
  exact ⟨g,fun i l u=>(same _ (by unfold endY at u;omega)).mpr (j _ l u)⟩
#print axioms Shelf.zPair
end Span
end
end Current.Wide.Arch

