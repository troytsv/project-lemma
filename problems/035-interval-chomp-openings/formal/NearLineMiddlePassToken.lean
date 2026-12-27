import NearLineMiddlePassInk
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
inductive Token | Z | Y | X | R | J | K
open Token

def cell (a c : Nat) : Token → Nat
 | Z => 3*a-3
 | Y => 3*a-2
 | X => 3*a-1
 | R => 3*a+(c-2)
 | J => 4*a-3
 | K => 4*a-2

def live (m : Marks) : Token → Bool
 | Z => m.z
 | Y => m.y
 | X => m.x
 | R => m.p
 | J => m.j
 | K => m.k

def play (m : Marks) : Token → Marks
 | Z => {m with z:=false,j:=false,k:=false}
 | Y => {m with y:=false,k:=false}
 | X => {m with x:=false}
 | R => {m with p:=false}
 | J => {m with j:=false}
 | K => {m with k:=false}

def change (w : EndBits) : Token → EndBits
 | Z | J => w.dropJ
 | Y | K => w.dropK
 | X => w
 | R => ⟨false,false,false,false⟩

variable {m : Marks} {n : Name}

theorem Panel.live (t : Token) (v : Panel a c m P) :
    P (cell a c t) ↔ Table.live m t := by
  rw [←v.matchUp]
  cases t <;> simp [marks,Table.live,cell]

theorem Panel.play (s : NearRim.Size a c) (t : Token) (v : Panel a c m P) :
    Panel a c (Table.play m t) (cut a c P (cell a c t)) := by
  have := s.width;have := s.offset
  have w := v.next s (x:=cell a c t) (by cases t <;> simp [cell] <;> omega)
    (by cases t <;> simp [cell] <;> omega)
  have eq : ink a c (cell a c t) m=Table.play m t := by
    cases t <;> simp only [cell,ink,Table.play,Marks.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals simp
    all_goals first | (intro _; apply decide_eq_true;omega) | omega
  rw [eq] at w;exact w

theorem Panel.blank (s : NearRim.Size a c) (v : Panel a c m P) (g : m.o=false)
    (l : 4*a≤x) (p : P x) : 5*a+1-c≤x := by
  have := s.width;have := s.offset
  have d : ¬P (3*a) := by rw [←v.matchUp] at g;simp [marks] at g;exact g
  by_cases j : 5*a+1-c≤x
  · exact j
  exact False.elim (d (v.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)))

theorem Panel.segment (s : NearRim.Size a c) (t : Token) (v : Panel a c m P) (g : m.o=false)
    (r : 4*a≤x) (j : x≤5*a-2) :
    cut a c P (cell a c t) x ↔ P x ∧
      (match t with
      | Z | J => x<5*a-3
      | Y | K => x<5*a-2
      | X => True
      | R => False) := by
  have := s.width;have := s.offset
  unfold cut;apply and_congr_right;intro p
  have := v.blank s g r p
  cases t <;> simp [cell,D] <;> omega

theorem Panel.flip (s : NearRim.Size a c) (t : Token) (v : Panel a c m P) (g : m.o=false) :
    tail a (cut a c P (cell a c t))=change (tail a P) t := by
  have := s.width;have := s.offset
  have e : pop (cut a c P (cell a c t)) (4*a) (5*a-4)=
      (match t with
      | R => 0
      | _ => pop P (4*a) (5*a-4)) := by
    cases t
    all_goals
      first | apply pop0 | apply popEq
      intro i j k
      rw [v.segment s _ g j (by omega)]
      simp <;> omega
  unfold tail
  rw [e]
  cases t <;> simp [change,EndBits.dropJ,EndBits.dropK, v.segment s _ g (by omega : 4*a≤5*a-4) (by omega),
    v.segment s _ g (by omega : 4*a≤5*a-3) (by omega),
    v.segment s _ g (by omega : 4*a≤5*a-2) (by omega)] <;> omega

end
end NearPass.Table
