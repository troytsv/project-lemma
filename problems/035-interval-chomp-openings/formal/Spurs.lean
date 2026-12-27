import Terrain
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


/- A chain of length l with up to two isolated points, or two branches
   meeting the first chain vertex at a common upper point. A second
   chain of length n is the reply side. -/
inductive Key
  | row : Nat → Key
  | one | two | join
  | reply : Nat → Key
  deriving DecidableEq

structure Fork where
  l : Nat
  u : Bool
  v : Bool
  z : Bool
  n : Nat
  deriving DecidableEq

namespace Fork
def sound (g : Fork) : Prop := g.z=true → g.u=true ∧ g.v=true ∧ 0<g.l

def fits (g : Fork) (x : Key) : Prop :=
  match x with
  | .row j => j<g.l
  | .one => g.u
  | .two => g.v
  | .join => g.z
  | .reply j => j<g.n

def move (g : Fork) : Key → Fork
  | .row j => {g with l:=j,z:=if j=0 then false else g.z}
  | .one => {g with u:=false,z:=false}
  | .two => {g with v:=false,z:=false}
  | .join => {g with z:=false}
  | .reply j => {g with n:=j}

def value (g : Fork) :=
  if g.z then (if g.l%2=0 then g.l-1 else g.l+1)
  else if g.u=g.v then g.l
  else if g.l%2=0 then g.l+1 else g.l-1

def openTop (g : Fork) := g.z=true ∧ g.l%2=0 ∨
  g.z=false ∧ ((g.u≠g.v ∧ g.l%2=1) ∨ (g.u=true ∧ g.v=true))

variable {x : Key} {g : Fork}
theorem after (h : g.sound) (f : g.fits x) : (g.move x).sound := by
  cases x <;> simp [fits,sound,move] at *
  · intro e d; have := h d; exact ⟨this.1,this.2.1,by omega⟩
  exact h

theorem changes (h : g.sound) (f : g.fits x) (s : g.n=g.value) :
    (g.move x).n≠(g.move x).value := by
  rcases g with ⟨l,b,d,e,m⟩
  cases x <;> cases b <;> cases d <;> cases e <;>
    simp [fits,sound,value,move] at * <;> by_cases ev : l%2=0 <;> (try simp [ev]) <;> repeat' first | split at * | omega

theorem drops (h : g.sound) (f : g.fits x) (b : ¬g.openTop) (d : ∀ j, x≠.reply j) :
    (g.move x).value<g.value := by
  rcases g with ⟨l,f1,f2,f3,m⟩
  cases x <;> cases f1 <;> cases f2 <;> cases f3 <;>
    simp [openTop,fits,sound,value,move] at * <;> by_cases ev : l%2=0 <;> (try simp [ev]) <;> repeat' first | split at * | omega

end Fork


end
end Twins
