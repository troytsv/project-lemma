import WPeakWord
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

inductive Spot (a p n g : Nat) : Nat → Ink → Prop
| T0 {i : Nat} : i<4 → Spot a p n g (5*i) ⟨tagT,3*a-(4-i),true⟩
| R0 {i : Nat} : i<4 → Spot a p n g (5*i+1) ⟨tagR,p+i,true⟩
| U0 {i : Nat} : i<4 → Spot a p n g (5*i+2) ⟨tagU,a+p+i,true⟩
| A : Spot a p n g 3 ⟨tagA,a-3,true⟩
| B : Spot a p n g 8 ⟨tagB,a-2,true⟩
| C : Spot a p n g 13 ⟨tagC,a-1,true⟩
| E0 {i : Nat} : i<3 → Spot a p n g (5*i+4) ⟨tagE,2*a-(3-i),true⟩
| X {i : Nat} : i<p → Spot a p n g (18+7*i) ⟨tagX,i,true⟩
| F {i : Nat} : i<p → Spot a p n g (19+7*i) ⟨tagF,2*a-p-3+i,true⟩
| W {i : Nat} : i+1<p → Spot a p n g (20+7*i) ⟨tagW,a+i,true⟩
| E {i : Nat} : i+1<p → Spot a p n g (21+7*i) ⟨tagE,2*a+i,true⟩
| T {i : Nat} : i+1<p → Spot a p n g (22+7*i) ⟨tagT,3*a+i,true⟩
| R {i : Nat} : i+1<p → Spot a p n g (23+7*i) ⟨tagR,p+(i+4),true⟩
| U {i : Nat} : i+1<p → Spot a p n g (24+7*i) ⟨tagU,a+p+(i+4),true⟩
| Z : Spot a p n g (7*p+13) ⟨tagZ,a+p-1,false⟩
| L {i : Nat} : p+3≤i → i<n → Spot a p n g (5*p+8+2*i) ⟨tagR,p+i,true⟩
| M {i : Nat} : p+3≤i → i<n → Spot a p n g (5*p+9+2*i) ⟨tagU,a+p+i,true⟩
| V {i : Nat} : n≤i → i<g → Spot a p n g (5*p+8+n+i) ⟨tagU,a+p+i,true⟩

variable {d e : Ink}
theorem Spot.bound (s : Size a p n g) (f : Spot a p n g i d) :
    i<5*p+8+n+g ∧ canvas a p n d.x := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  cases f <;> simp only [canvas] <;>omega

theorem Spot.matching (s : Size a p n g) (f : Spot a p n g i d) :
    matchAt (target a p) d := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  have z : Fan.present (target a p) d.x=true ↔ target a p d.x := by
    classical
    unfold Fan.present; exact decide_eq_true_iff
  change Fan.present (target a p) d.x=d.live
  rw [Bool.eq_iff_iff,z]
  cases f <;> simp only [target,cut,Interval.D,EvenCut.freeGame,hole,iff_true,Bool.false_eq_true,iff_false] <;> try omega
  simp
#print axioms Spot.matching
end
end Current.Wide.Peak

