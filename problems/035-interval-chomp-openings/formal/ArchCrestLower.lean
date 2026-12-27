import ArchCrestSteps
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CrestRead
theorem coverage (s : Size a c k n) (ev : n%2=0) (f : Room a c b P) (b₀ : 3*a+n≤b)
    (l : 2*a≤x) (v : x<3*a) :
    ∃ y, 2*a≤y ∧ y<3*a ∧ Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases z : i=0
  · subst i; exact ⟨2*a+n,by omega,by omega,initialD s ev f b₀⟩
  by_cases y : i≤n
  · exact ⟨2*a+k+i,by omega,by omega,diagonal s ev f b₀ (by omega) y⟩
  by_cases t : i≤k
  · exact ⟨2*a,by omega,by omega,laterEven s ev f b₀ (by omega) t⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤i)
  rw [←Nat.add_assoc]
  exact ⟨2*a+j,by omega,by omega,(diagonal s ev f b₀ (by omega : 1≤j)
    (by omega)).flip (by unfold D;omega)⟩

theorem lower (s : Size a c k n) (ev : n%2=0) (f : Room a c b P) (b₀ : 3*a+n≤b)
    (v : x<3*a) : ¬goodAt a c off P x := by
  by_cases e : x<2*a
  · exact fun p=>f.clear s (by have :=s.big;omega) ⟨x,e,p⟩
  obtain ⟨_,_,_,h⟩:=coverage s ev f b₀ (by omega) v
  exact h.reject

theorem oddOffset (b : 7≤c) (u : 2*c≤a) (v : a%2=0) (w : c%2=1)
    (h : Front a c (Physical.Board a c) (3*a+(c-1)) P) (e : x<3*a) :
    ¬goodAt a c off P x :=
  lower (k:=a-c) (n:=c-1) ⟨by omega,by omega,by omega,by omega,by omega⟩
    (by omega) (frontRoom (by unfold Region;omega) (by omega) h) (by omega) e
#print axioms coverage
#print axioms oddOffset
end CrestRead
end
end Current.Wide.Arch

