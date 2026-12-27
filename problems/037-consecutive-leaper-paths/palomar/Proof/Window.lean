module

public import Proof.Prescribe

@[expose] public section

namespace Thin
open Zebra

/-- A closed seed can be supplied separately from the two cycles used
    for the open path. Its contacts may be at unrelated layers. -/
def ClosedSeed (r n : ℕ) :=
  ∃ m, ∃ f : Fin m → Cell (3*r+1) n, m+2=2*(r+1)*n ∧
    IsPath (Leap r) f ∧ Closes (Leap r) f ∧
    ∃ x y u v, Boundary r 0 x y ∧ Link true f x y ∧ Boundary r 1 u v ∧ Link true f u v

def Sharp (r n : ℕ) :=
  (OpenAt r (3*r+1) n (2*(r+1)*n) ∧
    ∀ m, OpenAt r (3*r+1) n m → m ≤ 2*(r+1)*n) ∧
  (ClosedAt r (3*r+1) n (2*(r+1)*n-2) ∧
    ∀ m, ClosedAt r (3*r+1) n m → m+2 ≤ 2*(r+1)*n) ∧
  Force r n

variable {r n t : ℕ}

theorem ClosedSeed.lift (S : ClosedSeed r n) (hr : 3≤r) (q : ℕ) (eq : t=(4*r+2)*q) :
    ClosedAt r (3*r+1) (n+t) (2*(r+1)*(n+t)-2) := by
  obtain ⟨m,f,h,p,c,x,y,u,v,A,a,D,d⟩ := S
  obtain ⟨g,j,z,_⟩ := extend hr p (fun _ => c) A a D d q eq
  rw [Nat.mul_add _ n t,← h,show m+2+2*(r+1)*t-2=m+2*(r+1)*t by omega]
  exact ⟨g,j,z rfl⟩

/-- The two seed conditions at a single width certify sharpness with
    a prescribed jump on that entire arithmetic progression of widths. -/
theorem from_seed (hr : 3≤r) (hn : r+1<n) (O : TwoLists r n) (C : ClosedSeed r n)
    (q : ℕ) (eq : t=(4*r+2)*q) : Sharp r (n+t) := by
  have h := O.force hr (by omega) q eq
  exact ⟨⟨h.openAt (by omega),fun _ => open_bound hr (by omega)⟩,
    ⟨C.lift hr q eq,fun _ => closed_bound hr (by omega)⟩,h⟩

theorem sharp_multiples (hr : 3≤r) (q : ℕ) (hq : 0<q) (eq : n=(4*r+2)*q) :
    Sharp r n := by
  obtain ⟨P,C⟩ := exact_multiples hr q hq eq
  exact ⟨P,C,force_tiles hr q hq eq⟩

/-- Conditional reduction. For a fixed step, positive multiples of
    w=4r+2 are already settled. It suffices to supply the two kinds
    of seed for w+1, ..., 2w-1. Nothing is assumed at greater widths. -/
theorem window (hr : 3≤r)
    (seed : ∀ b, 4*r+2<b → b<8*r+4 → TwoLists r b ∧ ClosedSeed r b)
    (hn : 4*r+2≤n) : Sharp r n := by
  let w := 4*r+2
  let q := n/w
  let d := n%w
  have hw : 0<w := by unfold w; omega
  have hq : 0<q := Nat.div_pos hn hw
  have small : d<w := Nat.mod_lt n hw
  have div : w*q+d=n := Nat.div_add_mod n w
  by_cases z : d=0
  · exact sharp_multiples hr q hq (by rw [z,Nat.add_zero] at div; exact div.symm)
  obtain ⟨O,C⟩ := seed (w+d) (by unfold w at *; omega) (by unfold w at *; omega)
  have ds : w*(q-1)+w=w*q := by rw [← Nat.mul_succ,show (q-1).succ=q by omega]
  have e : n=w+d+w*(q-1) := by omega
  rw [e]
  exact from_seed hr (by unfold w; omega) O C (q-1) rfl

end Thin
