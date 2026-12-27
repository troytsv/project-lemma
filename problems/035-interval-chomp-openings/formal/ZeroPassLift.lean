import ZeroPassOne
import CrestPassRailAim
import CoastPassMixedLaw
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem liftCore (s : Bounds a c k m) (g : ZeroRead.Layer a c k m P)
    (q1 : P (3*a+1)) (gap : ∃ j,2≤j ∧ j≤m ∧ ¬P (3*a+j)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases u : x≤3*a
    · exact Narrow.allLow s g.f g.q0 q1 (g.mid _ (by omega) (by omega)) x u ⟨p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨y,q,f,low⟩:=g.above s b p
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (g.cap x p b).2
      obtain ⟨i,l,d,v⟩:=gap
      exact (Interval.recursion.mp r).2 ⟨y,q,ih _ (n ▸ dec) f
        ((low _ (by omega)).mpr q1) ⟨i,l,d,fun z=>v z.1.1⟩ rfl⟩
    by_cases l : x=3*a+1
    · subst x;exact g.one s q1 gap ⟨p,r⟩
    exact g.table s (by omega) (by omega) (.inl ⟨l,q1⟩) ⟨p,r⟩

theorem yLift (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (holes : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (top : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (miss : ∃ j,2≤j ∧ j≤m ∧ ¬P (3*a+j)) : Loss a c off P :=
  liftCore ⟨s,e,l,w⟩ ⟨f,q0,mid,top,holes,ev⟩ q1 miss

theorem evenTop (s : Bounds a c k m) : EvenY a c k m :=
  fun _=>yLift s.toSize s.e s.l s.w

theorem pureY (s : Bounds a c k m) : Narrow.NoX a c k m :=
  fun {_}=>yLift s.toSize s.e s.l s.w

#print axioms evenTop
#print axioms pureY

end
end Screen.DuoPass.FifthHigh
