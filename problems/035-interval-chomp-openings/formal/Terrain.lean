import ReadBlind
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


/- Number rows from 0 and columns from 1, from the outer edges toward
   the pivots. In the last positive row the numbering continues past
   the usual width if the negative rectangle reaches the tips alone. -/
structure Node where
  up : Bool
  t : Nat
  j : Nat
  deriving DecidableEq

structure Shape (a c i k h q d : Nat) : Prop where
  pos : 0<c
  lt : c<a
  width : a=c+k
  sides : k=i+h
  div : a=q*k+d
  rem : 0<d ∧ d≤k
  rows : 1≤q
  left : 0<i
  right : 0<h

def Inside (i h q d : Nat) (x : Node) :=
  x.t≤q ∧ 0<x.j ∧
    ((x.up=false ∧ x.j≤i) ∨
     (x.up=true ∧ (x.t<q → x.j≤h) ∧ (x.t=q → x.j<d)))

def offset (k i : Nat) (x : Node) :=
  if x.up then x.t*k+i+x.j else i-x.j

def num (a k i : Nat) (x : Node) := (1+x.t)*a+offset k i x

def Below (q d : Nat) (x y : Node) : Prop :=
  x=y ∨
  (x.up=y.up ∧ x.t<y.t ∧ y.j≤x.j) ∨
  (x.up=false ∧ y.up=true ∧ y.t=q ∧ d≤x.j+y.j)

variable {x y : Node}
theorem Shape.small (s : Shape a c i k h q d) : i<k ∧ k<a ∧ i<a := by
  have := s.width; have := s.pos; have := s.sides; have := s.right; omega

theorem Shape.bounds (s : Shape a c i k h q d) (u : Inside i h q d x) :
    offset k i x<a+i ∧ (x.t<q → offset k i x≤x.t*k+k) ∧
    (x.up=false → offset k i x<i) ∧
    (x.up=true → x.t*k+i<offset k i x) ∧
    (x.t<q → offset k i x<a) := by
  have := s.small; have := s.div; have := s.sides; have := s.rem
  have p := Nat.mul_le_mul_right k u.1
  have l : x.t<q → x.t*k+k≤q*k := by
    intro e; simpa [Nat.succ_mul] using Nat.mul_le_mul_right k (show x.t+1≤q by omega)
  unfold Inside at u; unfold offset
  by_cases e : x.t<q
  · have := l e; split <;> simp_all <;> omega
  have h : x.t=q := by omega
  rw [h] at *
  split <;> simp_all <;> omega

theorem Shape.pre (s : Shape a c i k h q d) (u : Inside i h q d x)
    (l : x.t+n<q+1) : offset k i x+n*k≤a+k := by
  have := Nat.mul_le_mul_right k (show x.t+n≤q by omega)
  rw [Nat.add_mul] at this
  have := (s.bounds u).1; have := s.div; have := s.small
  by_cases z : n=0
  · subst n; rw [Nat.zero_mul]; omega
  have := (s.bounds u).2.1 (by omega)
  omega

theorem Shape.locate (s : Shape a c i k h q d) (u : Inside i h q d x)
    (v : Inside i h q d y)
    (e : num a k i x+n*a≤num a k i y)
    (z : num a k i y≤num a k i x+n*a+n*k) :
    (x.t+n=y.t ∧ offset k i x≤offset k i y ∧ offset k i y≤offset k i x+n*k) ∨
    (x.t+n=y.t+1 ∧ x.up=false ∧ y.up=true ∧ y.t=q ∧ d≤x.j+y.j) := by
  let b := x.t+n
  have p := s.bounds u; have r := s.bounds v; have sm := s.small
  have id : num a k i x+n*a=(1+b)*a+offset k i x := by
    unfold b num; rw [← Nat.add_assoc,Nat.add_mul (1+x.t) n]; omega
  rw [id] at e z
  unfold num at e z
  have lo : y.t≤b := by
    apply Nat.le_of_not_gt; intro g
    have l := mulOrder a (1+b) (1+y.t) (by omega)
    have h := Nat.mul_le_mul_right k (show x.t+n+1≤q from
      Nat.le_trans (Nat.succ_le_of_lt g) v.1)
    rw [Nat.succ_mul,Nat.add_mul] at h
    have := v.1
    have := p.2.1 (by omega)
    have := s.div; have := s.rem; omega
  rcases Nat.eq_or_lt_of_le lo with z0|z0
  · rw [z0] at e z
    exact .inl ⟨z0.symm,by omega,by omega⟩
  have z1 : b=y.t+1 := by
    apply Classical.byContradiction; intro h0
    have t := Nat.mul_le_mul_right a (show 1+y.t+2≤1+b by omega)
    rw [Nat.add_mul,Nat.two_mul] at t
    omega
  rw [z1,← Nat.add_assoc,Nat.succ_mul] at e
  have hq : y.t=q := by have := v.1;omega
  have fx : x.up=false := by
    cases e0 : x.up
    · rfl
    · have := p.2.2.2.1 e0; omega
  have fy : y.up=true := by
    cases e0 : y.up
    · have := r.2.2.1 e0; omega
    · rfl
  have := s.div
  simp only [offset,fx,fy,hq,Bool.false_eq_true,↓reduceIte] at e
  exact .inr ⟨z1,fx,fy,hq,by omega⟩


end
end Twins
