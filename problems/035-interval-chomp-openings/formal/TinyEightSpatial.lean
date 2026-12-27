import TinyEightCubeCheck

namespace Interval.Eight.Cube

noncomputable section
open Classical
variable {a m n i y : Nat} {P Q : Board}

/-- The six low cells and the thirteen cells straddling a. -/
def cell (a i : Nat) := if i<6 then i else a-13+i

structure View (a : Nat) (P : Board) (m : Nat) : Prop where
  small : m < 2^19
  read : ∀ i, i<19 → (m.testBit i ↔ P (cell a i))

theorem write (a : Nat) (P : Board) (n : Nat) :
    ∃ m, m<2^n ∧ ∀ i, i<n → (m.testBit i ↔ P (cell a i)) := by
  induction n with
  | zero =>
    exact ⟨0,by decide,fun i h=>by omega⟩
  | succ n ih =>
    obtain ⟨m,l,h⟩:=ih
    rw [Nat.pow_succ]
    by_cases e:P (cell a n)
    · refine ⟨2^n+m,by omega,?_⟩
      intro i u
      by_cases w:i=n
      · subst i;simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,e]
      rw [Nat.testBit_two_pow_add_gt (show i<n by omega),h _ (by omega)]
    refine ⟨m,by omega,?_⟩
    intro i u
    by_cases w:i=n
    · subst i;simp [Nat.testBit_lt_two_pow l,e]
    exact h i (by omega)

theorem view (a : Nat) (P : Board) : ∃ m, View a P m := by
  obtain ⟨m,l,h⟩:=write a P 19
  exact ⟨m,l,h⟩

theorem View.sees {x : Nat} (v : View a P m) (h : i<19) (e : cell a i=x) :
    m.testBit i ↔ P x := by rw [←e]; exact v.read _ h

theorem View.center (v : View a P m) (lo : 31≤a) (l : 6≤y) (u : y<a-7) :
    View a (cut a 8 P y) m := by
  refine ⟨v.small,?_⟩
  intro i h
  rw [v.read _ h,cut]
  apply (and_iff_left _).symm
  unfold cell D
  split <;> omega

theorem View.hit (v : View a P m) (lo : 31≤a) (h : i<19) (act : m.testBit i) :
    View a (cut a 8 P (cell a i)) (child m i) := by
  constructor
  · exact Nat.lt_of_le_of_lt (by unfold child; split
                                 · exact Nat.le_trans (Nat.mod_le _ _) (Nat.sub_le ..)
                                 exact Nat.sub_le ..) v.small
  intro j hj
  rw [child_ok act,v.read _ hj,cut]
  apply and_congr_right
  intro _
  unfold D cell
  split <;> split <;> omega

def west (a : Nat) (P : Board) := pop P 6 (a-15)
def east (a : Nat) (P : Board) := pop P (a-15) (a-7)
def Roof (a : Nat) (P : Board) := ∀ x, P x → x<a+6

theorem hitWest (lo:31≤a) (h:i<19) :
    west a (cut a 8 P (cell a i)) = west a P := by
  apply popEq
  intro x l u
  refine and_iff_left ?_
  unfold D cell
  split <;> omega

theorem hitEast (lo:31≤a) (h:i<19) :
    east a (cut a 8 P (cell a i)) = east a P := by
  apply popEq
  intro x l u
  refine and_iff_left ?_
  unfold D cell
  split <;> omega

theorem cutWest (lo:31≤a) (l:6≤y) (u:y<a-15) (p : P y) :
    west a (cut a 8 P y)=west a P-1 ∧ east a (cut a 8 P y)=east a P ∧
    0<west a P := by
  have e : west a (cut a 8 P y)+1=west a P := by
    apply popDrop l u p;intro x v w;rw [cut]
    apply and_congr_right;intro _;unfold D;omega
  refine ⟨by omega,?_,by omega⟩
  apply popEq; intro x v w;exact and_iff_left (by unfold D;omega)

theorem cutEast (lo:31≤a) (l:a-15≤y) (u:y<a-7) (p : P y) :
    west a (cut a 8 P y)=west a P ∧ east a (cut a 8 P y)=east a P-1 ∧
    0<east a P := by
  have e : east a (cut a 8 P y)+1=east a P := by
    apply popDrop l u p;intro x v w;rw [cut]
    apply and_congr_right;intro _;unfold D;omega
  refine ⟨?_,by omega,by omega⟩
  apply popEq; intro x v w;exact and_iff_left (by unfold D;omega)
end
end Interval.Eight.Cube

