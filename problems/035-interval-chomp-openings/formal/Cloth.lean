import Inlays
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


def alt (j : Nat) := if j%2=1 then j+1 else j-1
def mate (x : Node) : Node := {x with j:=alt x.j}

def terminal (q : Nat) (x : Node) := x.up=true ∧ x.t=q

def Cloth (i h q d b : Nat) (x : Node) : Prop :=
  Inside i h q d x ∧
    ((x.up=false ∧ x.j<i) ∨
     (x.up=true ∧ x.t<q ∧ x.j≤b) ∨
     (terminal q x ∧ h≤x.j))

structure Loom (i h q d b : Nat) : Prop where
  ei : i%2=1
  eh : h%2=1
  ed : d%2=1
  eb : b%2=0
  small : b<h
  cover : d≤h+i

variable {x y : Node} {g : Fork} {b : Nat}
theorem altPair (l : 0<j) : alt (alt j)=j ∧ alt j≠j ∧ 0<alt j := by
  unfold alt;split <;> split <;> omega

theorem Loom.like (s : Loom i h q d b) (e : Cloth i h q d b x) :
    Cloth i h q d b (mate x) := by
  have := s.ei;have := s.eh;have := s.ed;have := s.eb;have := s.small
  rcases x with ⟨u,t,j⟩
  cases u <;> simp [mate,Cloth,terminal,Inside,alt] at * <;> split <;> omega

theorem Cloth.back (e : Cloth i h q d b x) :
    mate (mate x)=x ∧ ¬Below q d x (mate x) := by
  have := altPair e.1.2.1
  cases x with | mk a t j =>
    cases a <;> simp [mate,Below] at * <;> grind

theorem Cloth.intact (e : Cloth i h q d b x) (s : Placed i h q d b g)
    (a : inner i h g y) : ¬Below q d x y := by
  obtain ⟨u,p,rfl⟩ := a
  have z := s.floor _ p
  have l := s.allow _ p
  cases u <;> simp [Cloth,Inside,terminal,place,Below] at * <;> grind

def both (q d : Nat) (x y z : Node) :=
  Below q d x z ∨ Below q d y z

theorem Loom.pair (s : Loom i h q d b) (e : Cloth i h q d b x)
    (p : Cloth i h q d b y) :
    both q d x (mate x) y → both q d x (mate x) (mate y) := by
  have := s.ed
  have u := altPair e.1.2.1;have v := altPair p.1.2.1
  rcases x with ⟨sx,tx,jx⟩
  rcases y with ⟨sy,ty,jy⟩
  cases sx <;> cases sy <;>
    simp [both,mate,Below,alt,Node.mk.injEq] at * <;>
    split <;> split <;> omega


end
end Twins
