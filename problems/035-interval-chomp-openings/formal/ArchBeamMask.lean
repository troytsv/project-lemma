import ArchBankData
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Beam
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
structure Box where
  count : Nat
  value : Nat

def Box.read (v : Box) (s : Signal) : Bool :=
  decide (s.st<v.count) && (v.value >>> (4*s.st+2*s.bit.toNat+s.seen.toNat))%2==1
def Holds (v : Box) (s : Signal) : Prop := v.read s=true

def test (v : Box) (f : Signal → Bool) : Bool :=
  (List.range v.count).all fun t=>B.all fun p=>B.all fun q=>
    !v.read ⟨t,p,q⟩ || f ⟨t,p,q⟩

theorem useTest {v : Box} {f : Signal → Bool} (u : test v f=true)
    (s : Signal) (g : Holds v s) : f s=true := by
  obtain ⟨x,y,z⟩:=s
  unfold Holds at g
  have b:=of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  have q:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp u _ (List.mem_range.mpr b))
    y (bothB y)) z (bothB z)
  simpa [g] using q

def move (f : Run) (e : Bool) (t : Signal) (x y : Bool) : Signal :=
  ⟨f t.st x y,(t.bit ^^ x) ^^ y, if x then e else t.seen⟩
def testStep (f : Run) (e h : Bool) (p q : Box) :=
  test p fun t=>B.all fun x=>B.all fun y=>(h && y) || q.read (move f e t x y)
def Pass (f : Run) (e h : Bool) (p q : Box) : Prop :=
  ∀ t, Holds p t → ∀ x y, (h=true → y=false) → Holds q (move f e t x y)

theorem checkStep {f : Run} {p q : Box} {e h : Bool}
    (u : testStep f e h p q=true) : Pass f e h p q := by
  intro t g x y b
  have j :=List.all_eq_true.mp (List.all_eq_true.mp (useTest u t g) x (bothB x)) y (bothB y)
  have z:(h && y)=false := by cases h; rfl;rw [b rfl];rfl
  simpa only [z,Bool.false_or,Holds] using j
#print axioms checkStep
end Beam
end
end Current.Wide.Arch

