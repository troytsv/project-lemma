import RotorStart
namespace Interval.Rotor.Weft

def model (a : Nat) : Form :=
  ⟨6,6,6,if a < 28 then 16 else 17,1,by decide,by decide,by decide,by decide,by decide⟩

def Size (a : Nat) : Prop := 22≤a ∧ a≤52 ∧ a%2=0
def Range (k a : Nat) : Prop := Size a ∧ 1≤k ∧ k≤(model a).last
def Cell (k r j : Nat) : Prop :=
  (j<5 ∧ Range k (r+j)) ∨ (j=5 ∧ 0<r ∧ r≤47 ∧ 1≤k ∧ k≤17)
def tape (A : Matrix) (a : Nat) : Table := fun i => step A (a-i)
def label (family : Nat → Matrix) (a k : Nat) (H : Nat → Nat) : Prop :=
  eval (tape (family k) a) k H a 1 = 1
def seed (d a : Nat) := digit d a

theorem fits {a : Nat} (ha : Size a) : Fits (model a) a := by
  change 2*6≤a ∧ 6+6≤a ∧ a%2=(6+6)%2
  unfold Size at ha; omega

theorem cell {a k i : Nat} (u : Range k a) (hi : i<a) : Cell k (a-i) (min 5 i) := by
  by_cases w : i<5
  · left
    rw [show min 5 i=i by omega,show a-i+i=a by omega];exact ⟨w,u⟩
  right
  rcases u with ⟨⟨l,h,p⟩,x,y⟩
  change k≤if a<28 then 16 else 17 at y
  split at y <;> omega

def ordinary (a : Nat) : Nat := 16*a-26
def Opens (A : Matrix) (k : Nat) : Prop :=
  ∀ a, Range k a → ∀ i, i<a → (k=1 → i+6≤a) →
  (eval (tape A a) k (Start.word (model a) a k i) a 1 = 1 ↔ k*a+i=ordinary a)
def DomainOK (A : Matrix) (k d : Nat) : Prop :=
  ∀ a, Range k a → ∀ H, Good (model a) a k H →
     eval (tape A a) k H a (seed d a) = 1
end Interval.Rotor.Weft
