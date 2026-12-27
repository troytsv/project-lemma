import WeftBase
namespace Interval.Rotor.Weft
open Verify
def first (k : Nat) : Nat := if k=17 then 28 else 22
def widths (k : Nat) : Nat := if k=17 then 13 else 16
def row (k n : Nat) := first k+2*n
def count (k : Nat) : Nat := 47 + 5 * widths k
def column (k n : Nat) := if n<47 then n+1 else row k ((n-47)/5) - ((n-47)%5)
def truncated (n : Nat) := if n<47 then 5 else (n-47)%5
def idx (k r j : Nat) := if j=5 then r-1 else 47 + 5*((r+j-first k)/2) + j
def liftTable {α : Type} (k : Nat) (T : Nat → α) : Rect α := fun r j => T (idx k r j)
def test (k q : Nat) (A T : Matrix) (R : Rect Space) (J : Rect Hop) (n : Nat) :=
  entry k q A T R J (column k n) (truncated n)

theorem address {k a : Nat} (w : Range k a) :
    ∃ n, n < widths k ∧ a = row k n := by
  rcases w with ⟨⟨u,v,e⟩,l,h⟩
  change k ≤ if a<28 then 16 else 17 at h
  refine ⟨(a-first k)/2,?_⟩
  unfold widths row first
  (repeat' split at *) <;> omega

theorem represented {k r j : Nat} (h : Cell k r j) :
    ∃ n, n < count k ∧ r=column k n ∧ j=truncated n := by
  rcases h with ⟨l,w⟩|⟨rfl,u,v,_⟩
  · obtain ⟨m,h,e⟩:=address w
    refine ⟨47+5*m+j,?_⟩
    have p: (47+5*m+j-47)/5=m := by omega
    have b: (47+5*m+j-47)%5=j := by omega
    have h0: ¬47+5*m+j<47 := by omega
    rw [count,column,truncated,ite_eq_right h0,ite_eq_right h0,p,b]
    exact ⟨by omega, by omega,rfl⟩
  · refine ⟨r-1,?_⟩
    have h0: r-1<47 := by omega
    rw [count,column,truncated,ite_eq_left h0,ite_eq_left h0]
    exact ⟨by omega,by omega,rfl⟩

def rootTest (k d p : Nat) (R : Rect Space) (n : Nat) : Bool :=
  let a := row k n
  validM coord 0 (R a 0) 0 (seed d a) (seed p a) (fun _ => 1)

theorem byGrid {k q : Nat} {A T : Matrix} {d p : Nat}
    {R : Rect Space} {J : Rect Hop}
    (h : every (rootTest k d p R) (widths k) = true)
    (u : ∀ n, n < count k → test k q A T R J n) :
    verified k q A T d p := by
  refine ⟨R,J,?_,?_⟩
  · intro a ha
    obtain ⟨n,l,rfl⟩:=address ha
    exact atEvery h l
  · intro r j hj
    obtain ⟨n,l,rfl,rfl⟩:=represented hj
    exact u n l
#print axioms byGrid
end Interval.Rotor.Weft

