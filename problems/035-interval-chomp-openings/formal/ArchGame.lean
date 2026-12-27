import ArchProof
import ArchRange
import ArchCross
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins
variable {w : List Tile}

structure Certified (a k n : Nat) (w : List Tile) : Prop where
  table : ∃ p f, Fits p f w (line a k n) ∧ reaches p ⟨2,3,3,3,3⟩ ∧ has f ⟨2,0,0,0⟩

theorem Ready.down (s : Size a c k n) (h : Ready a c P) (l : 2*a≤x) (p : P y) (o : D a c x y) :
    P x := by
  have r:=s.region
  obtain ⟨u,v⟩:=(Gap.physicalD r).mp o
  have :=r.2.1
  refine h.ok.2 y p x ⟨by omega,?_⟩ u v
  rw [←Physical.monoid r.2.1,Interval.member r];omega

theorem recurrence (s : Size a c k n) (g : Certified a k n w) (h : Ready a c P) :
    accepts w 3 P ↔ ¬(Early a c P ∨
      ∃ x, (2*a≤x ∧ x≤4*a) ∧ P x ∧ accepts w 3 (cut a c P x)) := by
  obtain ⟨_,_,⟨e,m,t⟩,r,b⟩:=g.table
  have o :=inOrder t (order s)
  have d : down (D a c) w P := fun _ _ l _ p z=>h.down s ((between s t).mp l).1 p z
  rw [Wide.test e r (fun _=>.inl rfl) o,entry m b o d,carries s h t]
  simp only [between s t];rfl

theorem lowerBoard (s : Size a c k n) (g : Certified a k n w) (h : Ready a c P)
    (u : ∀ x, P x → x≤4*a) : accepts w 3 P ↔ Loss a c off P := by
  induction t : count P (4*a+1) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    rw [recurrence s g h,Interval.recursion,and_iff_right (show ¬off P from id)]
    apply not_congr
    constructor
    · rintro (⟨x,_,q⟩|⟨x,⟨l,r⟩,p,d⟩)
      · exact ⟨x,q⟩
      have a₁ := size_down (Q:=cut a c P x) (fun _ i=>i.1) p (fun i=>i.2 (.inl rfl))
        (4*a+1) (by omega)
      exact ⟨x,p,(ih _ (t ▸ a₁) (h.keep s l) (fun y b=>u y b.1) rfl).mp d⟩
    rintro ⟨x,p,d⟩
    by_cases b : x<2*a
    · exact .inl ⟨x,b,p,d⟩
    have r:=u x p
    have l:=Nat.le_of_not_lt b
    have a₁ := size_down (Q:=cut a c P x) (fun _ i=>i.1) p (fun i=>i.2 (.inl rfl))
      (4*a+1) (by omega)
    exact .inr ⟨x,⟨l,r⟩,p,(ih _ (t ▸ a₁) (h.keep s l) (fun y z=>u y z.1) rfl).mpr d⟩
#print axioms lowerBoard
end
end Current.Wide.Arch

