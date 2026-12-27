import ArchUpperRuns
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d : Nat}

structure Arc (a c k n j g d : Nat) (P : Pos) : Prop extends Room a c (3*a+n) P where
  offA : ¬P (4*a)
  startD : 2≤j
  endD : j<g
  stopH : g=n ∨ g+2=n
  choice : d=0 ∨ (d=1 ∧ j+1=n)
  suffix : ∀ i, j<i → i≤n → (P (3*a+k+i) ↔ i≤g)

def pair (a c j d : Nat) (P : Pos) := duo a c P (2*a+j) (3*a+d)
def stayed (a k j g d x : Nat) := x≠2*a+j ∧
  (x<3*a+j ∧ x≠3*a+d ∨ 3*a+k+j<x ∧ x≤3*a+k+g)

theorem Arc.shape (s : Size a c k n) (p : Arc a c k n j g d P) (l : 2*a≤x) :
    pair a c j d P x ↔ stayed a k j g d x := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  have h : ¬P (4*a):=p.offA
  unfold pair duo cut D stayed
  by_cases t : x<3*a+n
  · rw [and_iff_right (p.haveAt _ l t)];omega
  by_cases m : 3*a+k+j<x ∧ x<4*a
  · have e:=p.suffix (x-(3*a+k)) (by omega) (by omega)
    rw [show 3*a+k+(x-(3*a+k))=x by omega] at e
    rw [e];omega
  have u : P x → x≠4*a := by intro y he;exact h (he ▸ y)
  by_cases hv : P x
  · have :=u hv;omega
  simp only [hv,false_and,false_iff]; omega

theorem Arc.onP (s : Size a c k n) (p : Arc a c k n j g d P) (l : 2*a≤x)
    (u : stayed a k j g d x) :
    ink (pair a c j d P) x=true:=onB.mpr ((p.shape s l).mpr u)

theorem Arc.offP (s : Size a c k n) (p : Arc a c k n j g d P) (l : 2*a≤x)
    (u : ¬stayed a k j g d x) :
    ink (pair a c j d P) x=false:=offB.mpr (mt (p.shape s l).mp u)

theorem Arc.vertical (s : Size a c k n) (p : Arc a c k n j g d P)
    (x : j<i) (v : i≤g) : joint a k (pair a c j d P) i=behindH := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  simp only [joint,behindH,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply p.onP s | apply p.offP s
  all_goals try unfold stayed
  all_goals omega

theorem Arc.horizontal (s : Size a c k n) (p : Arc a c k n j g d P)
    (x : 1≤i) (v : i<j) (e : i≠d) : joint a k (pair a c j d P) i=first := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  simp only [joint,first,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply p.onP s | apply p.offP s
  all_goals try unfold stayed
  all_goals omega

theorem Arc.drop (s : Size a c k n) (p : Arc a c k n j g d P)
    (x : i=j) : joint a k (pair a c j d P) i=dropD := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  simp only [joint,dropD,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply p.onP s | apply p.offP s
  all_goals try unfold stayed
  all_goals omega

theorem Arc.gap (s : Size a c k n) (p : Arc a c k n j g d P)
    (x : i=d ∨ g<i) (v : 1≤i) (w : i≤n) : joint a k (pair a c j d P) i=blank := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have :=p.startD;have :=p.endD;have :=p.stopH;have :=p.choice
  simp only [joint,blank,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply p.onP s | apply p.offP s
  all_goals try unfold stayed
  all_goals omega
#print axioms Arc.shape
end Upper
end
end Current.Wide.Arch

