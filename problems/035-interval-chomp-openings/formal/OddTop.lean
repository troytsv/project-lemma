import Overlap
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

theorem eraseHigh (s : Full a c r P) (n : high a r P%2=1)
    (m : low a r P%2=0) (no : ¬alarm a r P) :
    ∃ j, j<a ∧ T a P j ∧ ok a r (cut a c P (a+j)) := by
  obtain ⟨j,l,h,p,k⟩ := popMin (show high a r P≠0 by omega)
  obtain ⟨u,v⟩ := hd s.toRange l h p
  have e : sameL a r P (cut a c P (a+j)) := by
    intro i d; rw [topMove h (by omega)]; exact and_iff_left (by omega)
  refine ⟨j,h,p,by omega,?_,by unfold except; omega⟩
  rintro ⟨x,b,w,⟨t,g⟩,d,q⟩
  by_cases a1 : r+x≤j
  · have re : right a r (cut a c P (a+j)) x=high a r (cut a c P (a+j)) := by
      unfold right high
      rw [Gap.add (T a (cut a c P (a+j))) (j:=r+x) (l:=r) (r:=a) (by omega) (by omega),
        pop0 (l:=r) (r:=r+x) (by intro i l h g; exact k i l (by omega) g.1),Nat.zero_add]
    omega
  have re : right a r (cut a c P (a+j)) x=right a r P x := by
    apply popEq; intro i l k; rw [topMove h k]; exact and_iff_left (by omega)
  rw [re] at g
  rw [e.prefix w] at t
  exact no ⟨x,b,w,⟨t,g⟩,e.head d,q⟩

theorem eraseLow (s : Full a c r P) (m : low a r P%2=1)
    (n : high a r P%2=0) (no : ¬alarm a r P) :
    ∃ j, j<a ∧ T a P j ∧ ok a r (cut a c P (a+j)) := by
  obtain ⟨j,_,h,p,k⟩ := Gap.popmax (show low a r P≠0 by omega)
  have := s.space
  have j0 : j<a := by omega
  obtain ⟨u,v⟩ := ld s.toRange h p
  have e : sameR a r P (cut a c P (a+j)) := by
    intro i l d; rw [topMove j0 d]; exact and_iff_left (by omega)
  refine ⟨j,j0,p,by omega,?_,by unfold except; omega⟩
  rintro ⟨x,b,w,⟨t,g⟩,d,q⟩
  by_cases a1 : j<x
  · have le : left a (cut a c P (a+j)) x=low a r (cut a c P (a+j)) := by
      unfold left low
      rw [Gap.add (T a (cut a c P (a+j))) (j:=x) (l:=0) (by omega) w,
        pop0 (l:=x) (r:=r) (by intro i l h g; exact k i (by omega) h g.1),Nat.add_zero]
    omega
  have le : left a (cut a c P (a+j)) x=left a P x := by
    apply popEq; intro i l k; rw [topMove j0 (by omega)]; exact and_iff_left (by omega)
  rw [le] at t
  rw [e.suffix] at g
  have be : b≤j := Nat.le_of_not_gt fun z => k b z d.1 d.2.1.1
  have h0 : first a r P b := by
    refine ⟨d.1,d.2.1.1,?_⟩
    intro i l q; exact d.2.2 _ l ((topMove j0 (by omega)).mpr ⟨q,by omega⟩)
  exact no ⟨x,b,w,⟨t,g⟩,h0,q⟩

theorem toEven (s : Full a c r P) (e : low a r P%2≠high a r P%2)
    (no : ¬alarm a r P) : ∃ j, j<a ∧ T a P j ∧ ok a r (cut a c P (a+j)) := by
  by_cases g : low a r P%2=1
  · exact eraseLow s g (by omega) no
  exact eraseHigh s (by omega) (by omega) no
end
end Layers
