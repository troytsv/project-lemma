import ArchSpanFreeY
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem highZ (s : Data a c k n) (f : Complete a c k P) (l : lo a k+2*a<z) (r : z<endZ a k) :
    ∃ i, lo a k≤i ∧ i<lo a k+a ∧ (z+1<lo a k+2*a+k → i≤lo a k+k) ∧ Answer a c P z i := by
  have :=s.ranges;unfold endZ at r
  have h : ∃ i, hi a<i ∧ i<lo a k+a ∧ i%2=0 ∧ i+a+k<z ∧ z<i+2*a ∧
      (z+1<lo a k+2*a+k → i≤lo a k+k) := by
    by_cases t:z<hi a+2*a+2
    · exact ⟨hi a+2,by omega⟩
    exact ⟨z-2*a+2-z%2,by omega⟩
  obtain ⟨i,u,d,o,g,q,w⟩:=h
  exact ⟨i,by omega,d,w,(crossZ s f u d o g q).flip (by unfold D;omega)⟩

theorem sideY (s : Data a c k n) (f : Complete a c k P) (l : lo a k+a≤y) (r : y<lo a k+2*a)
    (t : y≤hi a+a ∨ lo a k+a+k<y) :
    ∃ i, lo a k≤i ∧ i≤lo a k+k ∧ Answer a c P y i := by
  have :=s.ranges;obtain ⟨q,_⟩:=supply s f
  by_cases d:y=lo a k+a
  · subst y;exact ⟨_,by omega,by omega,startY s f (by omega)⟩
  by_cases b:y≤hi a+a
  · refine ⟨hi a+n,by omega,by omega,?_⟩
    exact (crossY s f (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).flip (by unfold D;omega)
  refine ⟨lo a k,Nat.le_refl _,by omega,?_⟩
  exact (stepLeft s f (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) r).flip
    (by unfold D;omega)

theorem midY (s : Data a c k n) (f : Complete a c k P) (l : hi a+a<y) (r : y<lo a k+a+k) :
    ¬goodAt a c off P y := by
  have :=s.ranges
  let i:=y+n-a+(1-y%2)
  apply Answer.reject (y:=i)
  unfold i
  exact (crossY s f (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).flip (by unfold D;omega)

theorem belowY (s : Data a c k n) (f : Complete a c k P) (l : x<lo a k+a) :
    ¬goodAt a c off P x := by
  have :=s.ranges;obtain ⟨v,_⟩:=supply s f
  by_cases u:x<lo a k
  · exact stopAt s.toSize s.no (by omega) f (by omega) (by omega)
  by_cases d:x≤hi a
  · exact noV s f (by omega) (by omega) d
  exact noU s f (by omega) l

theorem excluding (s : Data a c k n) (f : Complete a c k P) (l : x<endZ a k) (r : x≠lo a k+a+k) :
    ¬goodAt a c off P x := by
  have :=s.ranges;obtain ⟨v,_⟩:=supply s f
  by_cases t:x<lo a k+a
  · exact belowY s f t
  by_cases u:x<lo a k+2*a
  · by_cases g:x≤hi a+a ∨ lo a k+a+k<x
    · obtain ⟨_,_,_,p⟩:=sideY s f (by omega) u g
      exact p.reject
    exact midY s f (by omega) (by omega)
  by_cases d:x=lo a k+2*a
  · subst x;exact (firstZ s f (by omega)).reject
  obtain ⟨_,_,_,_,p⟩:=highZ s f (by omega) l
  exact p.reject
#print axioms excluding
end Span
end
end Current.Wide.Arch

