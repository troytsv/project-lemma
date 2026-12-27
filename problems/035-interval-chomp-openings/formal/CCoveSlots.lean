import CCoveWord
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

inductive Spot (a p n g t j : Nat) : Nat → Ink → Prop
| Y : Spot a p n g t j 0 ⟨tagY,p,true⟩
| H : Spot a p n g t j 1 ⟨tagH,a+p,true⟩
| Z : Spot a p n g t j 2 ⟨tagZ,p+1,true⟩
| K : Spot a p n g t j 3 ⟨tagK,a+p+1,true⟩
| R {i : Nat} : 2≤i → i<n → Spot a p n g t j (2*i) ⟨tagR,p+i,true⟩
| U {i : Nat} : 2≤i → i<n → Spot a p n g t j (2*i+1) ⟨tagU,a+p+i,true⟩
| V {i : Nat} : n≤i → i<g → Spot a p n g t j (n+i) ⟨tagU,a+p+i,true⟩
| A : Spot a p n g t j (n+g) ⟨tagA,a-3,decide (0<t)⟩
| D : Spot a p n g t j (n+g+1) ⟨tagD,2*a-3,decide (0<t)⟩
| B : Spot a p n g t j (n+g+2) ⟨tagB,a-2,decide (t≠2)⟩
| G : Spot a p n g t j (n+g+3) ⟨tagG,2*a-2,decide (t=1)⟩
| C : Spot a p n g t j (n+g+4) ⟨tagC,a-1,decide (t≠1)⟩
| M : Spot a p n g t j (n+g+5) ⟨tagT,3*a-p-4,decide (t=2)⟩
| X {i : Nat} : i<p → Spot a p n g t j (n+g+6+4*i) ⟨tagX,i,true⟩
| W {i : Nat} : i<p → Spot a p n g t j (n+g+7+4*i) ⟨tagW,a+i,decide (0<t ∨ i≠j)⟩
| F {i : Nat} : i<p → Spot a p n g t j (n+g+8+4*i) ⟨tagF,2*a-p-3+i,true⟩
| T {i : Nat} : i<p → Spot a p n g t j (n+g+9+4*i) ⟨tagT,3*a-p-3+i,decide (0<t ∨ j≤i)⟩
| I : Spot a p n g t j (n+g+6+4*p) ⟨tagI,3*a-3,decide (0<t)⟩
| J : Spot a p n g t j (n+g+7+4*p) ⟨tagJ,3*a-2,decide (t=1)⟩

variable {d e : Ink}
theorem Spot.bound (s : Size a p n g) (f : Spot a p n g t j i d) :
    i<n+g+8+4*p ∧ canvas a p n d.x := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  cases f <;> simp only [canvas] <;>omega

set_option maxHeartbeats 2000000 in
theorem Spot.matching (s : Size a p n g) (f : Spot a p n g t j i d) (b : mode p t j) :
    matchAt (target a p t j) d := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  have z : Fan.present (target a p t j) d.x=true ↔ target a p t j d.x := by
    classical
    unfold Fan.present; exact decide_eq_true_iff
  change Fan.present (target a p t j) d.x=d.live
  rw [Bool.eq_iff_iff,z]
  unfold mode at b
  unfold target
  split <;> cases f <;> simp only [decide_eq_true_eq,duo,cut,Interval.D,EvenCut.freeGame,hole,iff_true] <;> try omega
  case isTrue.A => simp_all
#print axioms Spot.matching
end
end Current.Cove
