import CoastPassMixed
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

structure Core (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  cap : ∀ z, P z → segment a k n z
  gap : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i)

structure Odd (a c k n : Nat) (P : Board) : Prop extends Core a c k n P where
  headX : ∃ i, 2≤i ∧ i≤n ∧ i%2=0 ∧ P (4*a+i) ∧ ∀ r, 2≤r → r<i → ¬P (4*a+r)
  left : pop P (4*a+2) (4*a+n+1)%2=1
  right : pop P (4*a+k+1) (5*a)%2=1

def matched (a k n : Nat) (P : Board) :=
  (P (4*a) ↔ P (3*a+k+n)) ∨ P (4*a+k+n)

theorem down (sz : Bounds a c k n) (f : Room a c (3*a) P) (p : P y)
    (l : 2*a≤x) (g : D a c x y) : P x := by
  have d:=(Gap.physicalD sz.region).mp g
  exact f.ok.2 y p _ (prepared sz _ l) d.1 d.2

theorem Core.take (sz : Bounds a c k n) (h : Core a c k n P)
    (b : 3*a+1<x) : Core a c k n (cut a c P x) := by
  obtain ⟨i,l,u,g⟩:=h.gap
  exact ⟨⟨h.f.toReady.keep sz.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
    ⟨h.q0,by unfold D;omega⟩,⟨h.q1,by unfold D;omega⟩,fun _ p=>h.cap _ p.1,
    i,l,u,fun t=>g t.1⟩

theorem Core.floorY (sz : Bounds a c k n) (h : Core a c k n P)
    (p : P y) (l : 4*a+k+1≤y) (_u : y<5*a) : 4*a+k+2<y := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨i,b,t,q⟩:=h.gap
  exact Nat.lt_of_not_ge (fun z=>q (down sz h.f p (by omega) (by unfold D;omega)))

theorem Core.fill (sz : Bounds a c k n) (h : Core a c k n P)
    (p : P y) (l : 4*a+k+1≤y) (u : y<5*a) (i : Nat) (r : n<i) (b : i≤k) :
    P (3*a+i) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  exact down sz h.f p (by omega) (by unfold D;omega)

theorem Odd.q2 (sz : Bounds a c k n) (h : Odd a c k n P) : P (3*a+2) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨i,l,u,e,q,_⟩:=h.headX
  exact down sz h.f q (by omega) (by unfold D;omega)

theorem Odd.mid (sz : Bounds a c k n) (h : Odd a c k n P) (i : Nat) (l : n<i) (u : i≤k) :
    P (3*a+i) := by
  obtain ⟨y,b,t,p⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by have :=h.right;omega)
  exact h.fill sz p b t i l u

theorem Odd.gap3 (sz : Bounds a c k n) (h : Odd a c k n P) :
    ∃ i, 3≤i ∧ i≤n ∧ ¬P (3*a+i) := by
  obtain ⟨i,l,u,p⟩:=h.gap
  have : i≠2 := fun t=>p (t ▸ h.q2 sz)
  exact ⟨i,by omega,u,p⟩

theorem greatest (p : pop P l u≠0) :
    ∃ x, l≤x ∧ x<u ∧ P x ∧ ∀ z, x<z → z<u → ¬P z := by
  induction u with
  | zero => exact False.elim (p rfl)
  | succ n ih =>
    by_cases g : l≤n ∧ P n
    · exact ⟨n,g.1,by omega,g.2,fun z l u=>by omega⟩
    have e : pop P l (n+1)=pop P l n := by
      rw [pop];split
      · rw [bit0 (fun q=>g ⟨by assumption,q⟩),Nat.add_zero]
      exact Nat.add_zero _
    obtain ⟨x,b,t,q,r⟩:=ih (by rwa [←e])
    refine ⟨x,b,by omega,q,?_⟩
    intro z a b p
    by_cases w : z=n
    · subst z;exact g ⟨by omega,p⟩
    exact r z a (by omega) p

#print axioms greatest
end Islands
end
end Screen.Coast.Narrow
