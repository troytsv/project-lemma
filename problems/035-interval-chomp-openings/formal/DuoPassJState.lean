import DuoPassJBase
import DuoPassJBack
import CoastPassMixed
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}


structure Crossed (a k m j i : Nat) (P : Board) : Prop where
  lower : j+3≤i
  upper : i≤m
  even : i%2=0
  band : ∀ z, i≤z → z≤k+i → P (3*a+z)
  low : ¬P (3*a+(i-1))
  high : ¬P (3*a+k+(i+1))
  lo : ∀ z, 3≤z → z<m → z%2=1 → z≠i-1 → z≠j → (P (3*a+z) ↔ P (3*a+z+1))
  hi : ∀ z, 4≤z → z≤m → z%2=0 → z≠i → (P (3*a+k+z) ↔ P (3*a+k+z+1))
  extra : i=m → ∃ y, j<y ∧ y+2≤m ∧ y%2=0 ∧ ¬P (3*a+y)

def Layout (a k m j : Nat) (P : Board) := Frame a k m j P ∨ ∃ i, Crossed a k m j i P

structure Position (a c k m j t : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 3≤j
  u : j<m
  o : j%2=1
  e : t%2=0
  tl : 2≤t
  tu : t<j
  low : ∀ z, z≤t → P (3*a+z)
  miss : ¬P (3*a+j)
  nextP : P (3*a+(j+1))
  top : ∀ z, P z → z≤4*a ∨ (4*a+1≤z ∧ z≤4*a+t ∧ z≠4*a+2) ∨ (4*a+k+j+1≤z ∧ z<5*a)
  below : ∀ z, 1≤z → z≤t → z≠2 → P (4*a+z)
  lay : Layout a k m j P
  debt : pop (CrestPass.hole a P) 2 (a+1)%2=1
  odd : pop P (4*a+k+3) (5*a)%2=1

theorem Position.q0 (g : Position a c k m j t P) : P (3*a) := g.low 0 (by omega)
theorem Position.q1 (g : Position a c k m j t P) : P (3*a+1) := g.low 1 (by have :=g.tl;omega)
theorem Position.q2 (g : Position a c k m j t P) : P (3*a+2) := g.low 2 g.tl

theorem Position.arc (s : Bounds a c k m) (g : Position a c k m j t P) : Arc a k m j P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=g.l;have :=g.u;have :=g.tu
  obtain ⟨z,l,u,d⟩:=popPoint (show pop P (4*a+k+3) (5*a)≠0 by have :=g.odd;omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
  have :=g.top _ d
  exact ⟨i,by omega,by omega,strip s g.f (by omega) (by omega) d⟩

theorem Position.mid (s : Bounds a c k m) (g : Position a c k m j t P) (x) (l : m<x)
    (u : x≤k+3) : P (3*a+x) := by
  obtain ⟨i,b,d,t⟩:=g.arc s
  have :=g.l
  exact t _ (by omega) (by omega)

theorem Position.lower (s : Bounds a c k m) (g : Position a c k m j t P)
    (x : Nat) (l : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.w;have :=s.l
  exact Narrow.allLow s g.f g.q0 g.q1 (g.mid s _ (by omega) (by omega)) x l

theorem Crossed.unique (s : Bounds a c k m) (g : Position a c k m j t P)
    (p : Crossed a k m j i P) (l : 4*a+k+3≤z) (u : z<5*a) (w : P z) :
    z=4*a+k+i := by
  have := s.sum; have := s.offset; have := s.w; have :=g.l
  have := p.lower; have := p.upper
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤z by omega)
  have b := strip s g.f (i:=j) (by omega) (by omega) w
  by_cases d : i<j
  · exact False.elim (p.high (by rw [Nat.add_assoc]; exact b _ (by omega) (by omega)))
  by_cases d : j<i
  · exact False.elim (p.low (b _ (by omega) (by omega)))
  omega

theorem Position.xrow (s : Bounds a c k m) (g : Position a c k m j t P)
    (z) (l : 1≤z) (u : z≤m) : P (4*a+z) ↔ z≤t ∧ z≠2 := by
  have :=s.w;have :=s.l
  exact ⟨fun p=>by have :=g.top _ p;omega,fun d=>g.below _ l d.1 d.2⟩

theorem Position.xOdd (s : Bounds a c k m) (g : Position a c k m j t P) :
    pop P (4*a+1) (4*a+m+1)%2=1 := by
  have :=g.tl;have :=g.tu;have :=g.u;have :=g.e
  have h:=popDrop (P:=fun z=>z≤4*a+t) (Q:=P) (x:=4*a+2)
    (by omega : 4*a+1≤4*a+2) (by omega : 4*a+2<4*a+m+1) (by omega)
    (by
      intro z l u
      obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      rw [g.xrow s _ (by omega) (by omega)];omega)
  rw [Rim.popAdd (fun z=>z≤4*a+t) (by omega : 4*a+1≤4*a+t+1) (by omega), popfull (P:=fun z=>z≤4*a+t) (by intro z l u;omega),
    pop0 (P:=fun z=>z≤4*a+t) (by intro z l u;omega)] at h
  omega
#print axioms Position.lower

end
end Screen.DuoPass.Y.Jump

