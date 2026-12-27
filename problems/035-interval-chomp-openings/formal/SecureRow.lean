import Retreat
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

theorem Veil.backB (s : Veil a c r m J) (odd : totalB a P%2=1)
    (no : ¬alarm a r P) :
    ∃ j, j<a ∧ T a P j ∧ refuge a r m (cut a c P (a+j)) := by
  obtain ⟨j,u,p,h⟩ := trimB s.toRange odd
  by_cases g : safe a r P
  · have d := keepSafe s.toRange g u h
    exact ⟨j,u,p,shelter d,.inl ⟨h.2.2,d⟩⟩
  have i : ∃ x, x≤r ∧ pair a r P x := by
    apply Classical.byContradiction; intro n
    exact g (fun x d v => n ⟨x,d,v⟩)
  obtain ⟨x,d,k⟩ := i
  obtain ⟨y,_,l,w⟩ := popPoint (show left a P x≠0 by have := k.1; omega)
  obtain ⟨b,f⟩ := firstOf (P:=P) (a:=a) (r:=r)
    (Nat.ne_of_gt (contains (by omega) (by omega) w))
  have q : b%2=1 := by
    apply Classical.byContradiction; intro z; exact no ⟨x,b,d,k,f,by omega⟩
  by_cases second : b=1 → ∃ i, b<i ∧ i<m ∧ T a P i
  · exact ⟨j,u,p,s.trimHead f q second u h⟩
  have := f.1; have := s.coord
  refine ⟨b,by omega,f.2.1,s.noSmall ?_⟩
  intro i k t
  obtain ⟨v,u⟩ := (topMove (by omega) (by omega)).mp t
  have := f.le v
  exact second (fun _ => ⟨i,by omega,k,v⟩)

/-- With all A and no C, odd-sized B always wins.
    The even test gives a sufficient family of losses. -/
theorem Veil.fullRow (s : Veil a c r m J) (f : Base a c r m P) (n : endRow a P) :
    (Loss a c J P → totalB a P%2=0) ∧
    (totalB a P%2=0 → refuge a r m P → Loss a c J P) := by
  induction k : totalB a P using Nat.strongRecOn generalizing P with
  | ind b ih =>
    have up (i) (l : i<a) (p : T a P i) :=
      ih (totalB a (cut a c P (a+i))) (by have := cutCount i c l p; omega)
        (f.up (x:=a+i) (by omega)) (noRoof n (a+i) c) rfl
    constructor
    · intro w
      have q := (recursion.mp w).2
      have no : ¬alarm a r P := by
        rintro ⟨i,b,l,g,h,v⟩
        exact q ⟨i,f.floor _ (by have := f.rd; omega),(s.shortTest f l n).mpr ⟨g,b,h,v⟩⟩
      apply Classical.byContradiction; intro t
      obtain ⟨i,l,p,y⟩ := s.backB (P:=P) (by omega) no
      have := cutCount i c l p
      exact q ⟨a+i,p,(up i l p).2 (by omega) y⟩
    intro e y
    refine recursion.mpr ⟨s.fresh f.four,?_⟩
    rintro ⟨x,p,w⟩
    by_cases d : x<a
    · by_cases l : x≤r
      · obtain ⟨q,b,k,v⟩ := (s.shortTest f l n).mp w
        exact y.1 ⟨x,b,l,q,k,v⟩
      exact s.far f n y (by omega) d w
    obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    have l : i<a := by have := (f.field n).bound _ p; omega
    have := cutCount i c l (show T a P i from p)
    have := (up i l p).1 w
    omega

#print axioms Veil.fullRow
end
end Layers
