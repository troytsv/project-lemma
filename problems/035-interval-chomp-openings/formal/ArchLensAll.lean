import ArchTideWin
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
/-- Exact test through the entire second row, with no upper bound on the input board. -/
def chart (a k n : Nat) (P : Pos) (x : Nat) :=
  (∃ j, x=2*a+j ∧ 2≤j ∧ j<n ∧ j%2=0 ∧ square a k j P) ∨
  (∃ j, x=2*a+j ∧ n≤j ∧ j≤k+1 ∧ strip a n j P) ∨
  (x=3*a-1 ∧ Tide.endRule a k P)

theorem all (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Room a c b P) (u : 3*a+n≤b) (r : x<3*a) :
    goodAt a c off P x ↔ chart a k n P x := by
  have :=s.sum;have :=s.offset;have :=s.big
  constructor
  · intro p
    by_cases e:x=3*a-1
    · subst x;exact .inr (.inr ⟨rfl,(Tide.last s o (by omega) h u).mp p⟩)
    by_cases d:x<2*a
    · exact False.elim (h.clear s (by omega) ⟨x,d,p⟩)
    by_cases l:2*a+k+2≤x
    · exact False.elim ((middle s o h.toReady (h.haveAt _ (by omega) (by omega))
        (h.haveAt _ (by omega) (by omega)) (fun y i t=>h.haveAt y (by omega) (by omega))
        l (by omega)).reject p)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
    by_cases g:n≤j
    · exact .inr (.inl ⟨j,rfl,g,by omega,(far s o (by omega) h u g (by omega)).mp p⟩)
    by_cases z:j=0
    · subst j;exact False.elim ((Relay.left s o h (by omega)).reject p)
    by_cases t:j%2=1
    · have y:=Upper.oddReturn s o h.toReady (i:=j) (j:=n-1) (by omega)
        (by omega) t (by omega) (by omega) (fun y l r=>h.haveAt y l (by omega))
        (fun y l r=>h.haveAt y (by omega) (by omega)) (fun y l r=>h.haveAt y (by omega) (by omega))
      exact False.elim (y.reject p)
    exact .inl ⟨j,rfl,by omega,by omega,by omega,
      (small s o w h (j:=j) (by omega) (by omega) (by omega) (by omega)).mp p⟩
  rintro (⟨j,rfl,l,g,d,q⟩|⟨j,rfl,l,g,q⟩|⟨rfl,q⟩)
  · exact (small s o w h (by omega) l g d).mpr q
  · exact (far s o (by omega) h u l g).mpr q
  exact (Tide.last s o (by omega) h u).mpr q
#print axioms all
end Lens
end
end Current.Wide.Arch

