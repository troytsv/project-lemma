import ArchRelayEdgePairs
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem Edge.loss (s : Size a c n n) (h : Edge a c n P)
    (v : Portable a c n n) (f : Foundation a c n n) : Loss a c off P := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  rw [Interval.recursion]
  refine ⟨id,?_⟩
  rintro ⟨x,p⟩
  by_cases b : x<2*a
  · exact h.clear s ⟨x,b,p⟩
  have w:=(h.points _ (by omega)).mp p.1
  rcases (show x=2*a ∨ x=2*a+1 ∨ (2*a+3≤x ∧ x≤2*a+n) ∨
        (2*a+n+2≤x ∧ x<2*a+n+n) ∨ x=2*a+n+n ∨
        x=3*a ∨ x=3*a+1 ∨ x=4*a+1 by omega) with
    (rfl|rfl|⟨l,r⟩|⟨i,j⟩|rfl|rfl|rfl|rfl)
  · exact (edgeLeft s h).reject p
  · exact ((pairD s h v).flip (by unfold D;omega)).reject p
  · exact (third s h f l r).reject p
  · exact (middle s s.odd h.toReady ((h.points _ (by omega)).mpr (by omega))
      ((h.points _ (by omega)).mpr (by omega)) (h.nMoves s) i j).reject p
  · exact ((pairQ s h v).flip (by unfold D;omega)).reject p
  · exact (pairD s h v).reject p
  · exact (pairQ s h v).reject p
  exact ((third s h f (x:=2*a+3) (by omega) (by omega)).flip (by unfold D;omega)).reject p

theorem shortCase (s : Size a c n n) (v : Portable a c n n) (f : Foundation a c n n)
    (h : Room a c b P) (u : 4*a≤b) :
    goodAt a c off P (2*a+(n+1)) ↔
       pop P (4*a+1) (4*a+(n+1))%2=0 ∧ ¬P (4*a+1) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  by_cases p : P (4*a+1)
  · have e:=border s h u p
    have g : Answer a c P (2*a+(n+1)) (2*a+2) :=
      h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) (e.loss s v f)
    exact iff_of_false g.reject (fun w=>w.2 p)
  rw [and_iff_left p,localTest s s.odd f h u (show n<n+1 by omega) (Nat.le_refl _)
    (by omega) (.inr p),show n+1-n=1 by omega]

theorem shortOpening (s : Size a c n n) (v : Portable a c n n) (f : Foundation a c n n) :
    goodAt a c off (trunc a c (4*a+1)) (2*a+(n+1)) := by
  rw [shortCase s v f (frontRoom s.region (by omega) (frontTrunc s (Nat.le_refl _))) (by omega)]
  refine ⟨?_,fun p=>Nat.lt_irrefl _ p.2⟩
  rw [pop0 (by intro y l _ p;exact Nat.not_le.mpr p.2 l)]
#print axioms Edge.loss
#print axioms shortCase
end Relay
end
end Current.Wide.Arch

