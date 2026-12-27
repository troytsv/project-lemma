import ArchEdge
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Classical in
def ink (P : Pos) (x : Nat) : Bool := decide (P x)
def odd (j : Nat) := decide (j%2=1)
theorem inkNat (P : Pos) (x) : (ink P x).toNat=bit P x := by
  by_cases e : P x <;>simp [ink,e,bit]
theorem inkOn : ink P x=true ↔ P x := by simp [ink]
theorem oddNat (j) : (odd j).toNat=j%2 := by
  unfold odd
  by_cases h : j%2=1
  · simp [h]
  simp [show j%2=0 by omega]

theorem popFront (P : Pos) (e : x<y) :
    pop P x y=bit P x+pop P (x+1) y := by
  have q : pop P x x=0 := pop0 (by intro z h j; omega)
  rw [Rim.popAdd P (j:=x+1) (by omega) e,pop,q,ite_eq_left (Nat.le_refl x),Nat.zero_add]

theorem toggle (d p : Bool) (x : Nat) :
    (p.toNat+x)%2=d.toNat ↔ x%2=(d != p).toNat := by
  cases d <;> cases p <;>simp <;>omega

theorem bump (P : Pos) (e : x<y) (d : Bool) :
    pop P x y%2=d.toNat ↔ pop P (x+1) y%2=(d != ink P x).toNat := by
  rw [popFront P e,← inkNat,toggle]

def flag (s : State) (d q : Bool) : Bool :=
  if d then if q then s.w else s.d else if q then s.q else s.e

def move (s : State) (p r j : Bool) : State := (s.readQ r).readD p j

theorem moved (s : State) (d q p r j : Bool) :
    flag (move s p r j) d q = flag s (d != p) (q != r) := by
  cases d <;> cases q <;> cases p <;> cases r <;> rfl

theorem fresh (s : State) (d q p j : Bool) :
    flag (s.readN p j) d q=true ↔ flag s d q=true ∨ d=false ∧ q=false ∧ s.odd=true := by
  cases d <;> cases q <;> simp [flag,State.readN]

theorem pass (s : State) (d q p r t j : Bool) :
    flag ((move s p r j).readN t j) d q=true ↔
    flag s (d != p) (q != r)=true ∨ d=false ∧ q=false ∧ s.odd=true := by
  rw [fresh,moved]
  suffices (move s p r j).odd=s.odd by rw [this]
  cases p <;>cases r <;> rfl

theorem shiftPos (h : b<i) (d q : Bool) :
    Possible a k n P b i d q ↔
    Possible a k n P (b+1) i (d != ink P (2*a+b)) (q != (decide (0<b) && ink P (3*a+b))) := by
  unfold Possible
  rw [bump P (x:=2*a+b) (by omega : 2*a+b<2*a+i), Nat.add_assoc (2*a) b 1,
    and_iff_right (show max 1 b≤i by omega),and_iff_right (show max 1 (b+1)≤i by omega)]
  by_cases hb : 0<b
  · rw [Nat.max_eq_right hb,Nat.max_eq_right (by omega : 1≤b+1),bump P (by omega : 3*a+b<3*a+i),
      Nat.add_assoc (3*a) b 1,decide_eq_true hb,Bool.true_and]
  have e : b=0:=by omega
  subst b
  simp
#print axioms shiftPos
end
end Current.Wide.Arch

