import RegionCount
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

def L (a c : Nat) (P : Board) := pop P a (2*a-c+1)
def M (a c : Nat) (P : Board) := pop P (2*a) (3*a-c)
def N (a c : Nat) (P : Board) := pop P (3*a-c+1) (3*a)
def Z (a c : Nat) (P : Board) := pop P (3*a+1) (4*a-c)
def first (a : Nat) (P : Board) := bit P (3*a)

def Least (a c : Nat) (P : Board) (y : Nat) : Prop :=
  2*a≤y ∧ y<3*a-c ∧ P y ∧ ∀ t, 2*a≤t → t<y → ¬P t
def Last (a c : Nat) (P : Board) (v : Nat) : Prop :=
  3*a-c+1≤v ∧ v<3*a ∧ P v ∧ ∀ t, v<t → t<3*a → ¬P t

def Even (a c : Nat) (P : Board) : Prop :=
  L a c P%2=0 ∧ M a c P%2=0 ∧ N a c P%2=0 ∧ (first a P+Z a c P)%2=0
def Odd (a c : Nat) (P : Board) : Prop :=
  M a c P%2=1 ∧ N a c P%2=1 ∧ Z a c P%2=0 ∧
  ∃ y v, Least a c P y ∧ Last a c P v ∧ (L a c P+y+v+first a P)%2=0
def test (a c : Nat) (P : Board) : Prop := Even a c P ∨ Odd a c P

structure Shape (a c : Nat) (P : Board) : Prop where
  pos : 0<c
  lt : c<a
  within : ∀ x, P x → (a≤x ∧ x≤2*a-c) ∨ (2*a≤x ∧ x<3*a-c) ∨
    (3*a-c+1≤x ∧ x<3*a ∧ x+2*c≤4*a) ∨ (3*a≤x ∧ x<4*a-c)
  lower : ∀ y, P y → ∀ x, a≤x → x≤2*a-c → D a c x y → P x
  middle : ∀ y, P y → 3*a≤y → ∀ t, 2*a≤t → t+a≤y → P t
  sep : ∀ y, 2*a≤y → y<3*a-c → P y →
    ∀ v, 3*a-c+1≤v → v<3*a → P v → y+a<v+c

theorem Shape.keep (s : Shape a c P) (x : Nat) : Shape a c (cut a c P x) := by
  have := s.lt
  refine ⟨s.pos,s.lt,fun t h => s.within t h.1,?_,?_,?_⟩
  · intro y p z h k d
    exact ⟨s.lower y p.1 z h k d,fun f => p.2 (D.trans f d)⟩
  · intro y p h t l u
    have k := s.within _ p.1
    exact ⟨s.middle y p.1 h t l u,fun f => p.2 (D.trans f (by unfold D; omega))⟩
  · exact fun t l u h b i j g => s.sep t l u h.1 b i j g.1

theorem Shape.bound (s : Shape a c P) (p : P x) : a≤x ∧ x<4*a-c := by
  have := s.lt
  have w := s.within _ p
  omega

theorem Shape.upper (s : Shape a c P) (lo : 3*a-c+1≤v) (hi : v<3*a)
    (p : P v) : v+2*c≤4*a := by
  have := s.lt
  have w := s.within _ p
  omega

theorem popmax {l r : Nat} (h : pop P l r ≠ 0) :
    ∃ v, l≤v ∧ v<r ∧ P v ∧ ∀ t, v<t → t<r → ¬P t := by
  induction r with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    obtain ⟨w,f,g,_⟩ := popPoint h
    by_cases hn : P n
    · exact ⟨n,by omega,by omega,hn,by intro t j k; omega⟩
    rw [pop,bit0 hn] at h
    obtain ⟨v,d,e,p,j⟩ := ih (by split at h <;> omega)
    refine ⟨v,d,by omega,p,?_⟩
    intro t u b
    by_cases ht : t=n
    · exact ht.symm ▸ hn
    exact j _ u (by omega)

theorem add {l r : Nat} (P : Board) (u : l≤j) (v : j≤r) :
    pop P l r = pop P l j + pop P j r := by
  induction v with
  | refl => rw [pop0 (l:=j) (r:=j) (by intro z h d; omega),Nat.add_zero]
  | @step k h ih =>
    rw [pop,pop,ite_eq_left (show j≤k from h),ite_eq_left (show l≤k from Nat.le_trans u h),ih,Nat.add_assoc]

theorem existsLeast (h : M a c P≠0) : ∃ y, Least a c P y := by exact popMin h
theorem existsLast (h : N a c P≠0) : ∃ v, Last a c P v := by exact popmax h

theorem Least.eq (h : Least a c P y) (g : Least a c P t) : y=t := by
  have : ¬t<y := fun k => h.2.2.2 t g.1 k g.2.2.1
  have : ¬y<t := fun k => g.2.2.2 y h.1 k h.2.2.1
  omega

theorem Last.eq (h : Last a c P v) (g : Last a c P t) : v=t := by
  have : ¬v<t := fun k => h.2.2.2 t k g.2.1 g.2.2.1
  have : ¬t<v := fun k => g.2.2.2 v k h.2.1 h.2.2.1
  omega

theorem Least.survives (h : Least a c P y) (k : ¬D a c x y) :
    Least a c (cut a c P x) y :=
  ⟨h.1,h.2.1,⟨h.2.2.1,k⟩,fun t u v p => h.2.2.2 t u v p.1⟩

theorem Last.survives (h : Last a c P v) (k : ¬D a c x v) :
    Last a c (cut a c P x) v :=
  ⟨h.1,h.2.1,⟨h.2.2.1,k⟩,fun t u v p => h.2.2.2 t u v p.1⟩

theorem Shape.interior (s : Shape a c P) (u : Least a c P y)
    (h : Last a c P v) (odd : (L a c P+y+v)%2=1) :
    ∃ x, y<x+a ∧ x+2*a<v+c ∧ P x := by
  obtain ⟨d,e,f,_⟩ := u
  obtain ⟨g,i,j,_⟩ := h
  have := s.lt
  have q := s.upper g i j
  have r := s.sep y d e f v g i j
  have left : pop P a (y-a+1) = y-a+1-a :=
    popfull fun t l k => s.lower y f _ l (by omega) (by unfold D; omega)
  have right : pop P (v+c-2*a) (2*a-c+1) = 2*a-c+1-(v+c-2*a) :=
    popfull fun t l k => s.lower v j _ (by omega) (by omega) (by unfold D; omega)
  unfold L at odd
  rw [add P (j:=y-a+1) (by omega) (by omega),add P (l:=y-a+1) (j:=v+c-2*a)
      (by omega) (by omega),left,right] at odd
  obtain ⟨x,l,k,p⟩ := popPoint (P:=P) (l:=y-a+1) (r:=v+c-2*a) (by omega)
  exact ⟨x,by omega,by omega,p⟩

end
end Gap
