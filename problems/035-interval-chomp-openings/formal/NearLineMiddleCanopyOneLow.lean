import NearLineMiddleCanopyOneEven
namespace NearPass.Index
open Interval NearRim Hall
variable {a c r i : Nat} {P : Board}

theorem Cover.head (s : Size a c) (u : Cover a c P) : Single.Head a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact ⟨u.toFrame,u.row,fun z l b => u.left _ l (by omega),u.high⟩

theorem Cover.lowB (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (u : Cover a c P) (last : ¬ P (3*a-1))
    (l : 3≤i) (r : i<c-2) (o : i%2=1) : ¬goodAt a c off P (a+i) :=
  (u.head s).lowB s sw l r o (fun _=>last) (.inl last)

#print axioms Cover.lowB
end NearPass.Index

