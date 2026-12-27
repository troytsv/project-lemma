import EvenRayDiag
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

structure Mosaic (a r : Nat) (P : Board) : Prop where
  floor : Floor a P
  bnd : ∀ z, P z → z<2*a+r
  gap : ¬P (2*a+r-2)

def parity (a m r : Nat) (P : Board) :=
  ∀ i, Check m r i → window a m i P%2=1

theorem Mosaic.stay (g : Mosaic a r P) (c) (l : 2*a≤x) : Mosaic a r (cut a c P x) :=
  ⟨g.floor.stay _ l,fun _ v => g.bnd _ v.1,fun t => g.gap t.1⟩

theorem window_exists (s : Size a c r m) (l : 2*a<x) (u : x<2*a+r) :
    ∃ i, Check m r i ∧ 2*a+i-m≤x ∧ x<2*a+i := by
  have := s.rm; have := s.ev; have := s.od; have := s.m3
  unfold Check
  by_cases e : x≤2*a+m
  · exact ⟨m+1,by omega⟩
  exact ⟨x-2*a+2-x%2,by omega⟩

theorem Mosaic.oddLoss (g : Mosaic a r P) (s : Size a c r m)
    (v : ¬P (2*a)) (w : parity a m r P) : Loss a c off P := by
  refine recursion.mpr ⟨fun e => e,?_⟩
  rintro ⟨x,t⟩
  by_cases h : x<a
  · have d := g.floor.spine s h t
    have := (checkMove s g.floor d).mp t; have := w x d; omega
  by_cases k : x<2*a
  · have := g.floor.limb s (by omega) k t
    subst x
    exact (g.floor.gate s g.gap).right.block t
  have hi := g.bnd _ t.1
  have le : 2*a<x := Nat.lt_of_le_of_ne (by omega) (fun e => v (e.symm ▸ t.1))
  obtain ⟨i,b,l,u⟩ := window_exists s le hi
  exact (inWindow s g.floor b (w i b) l u t.1).right.block t

theorem Mosaic.classify (g : Mosaic a r P) (s : Size a c r m) :
    Loss a c off P ↔ ¬P (2*a) ∧ parity a m r P := by
  refine ⟨fun w => ?_,fun ⟨u,v⟩ => g.oddLoss s u v⟩
  have q : parity a m r P := by
    intro i d
    have e : window a m i P%2≠0 := fun v =>
      (recursion.mp w).2 ⟨i,stackWin s g.floor d v⟩
    omega
  refine ⟨?_,q⟩
  intro p
  refine (recursion.mp w).2 ⟨2*a,p,(g.stay c (Nat.le_refl _)).oddLoss s (fun h => h.2 (.inl rfl)) ?_⟩
  intro i d
  have := s.am; have := d.1; have := d.2.1
  have f : window a m i (cut a c P (2*a))=window a m i P :=
    popEq (fun _ _ _ => and_iff_left (by unfold D; omega))
  rw [f]; exact q i d

theorem Mosaic.moves (g : Mosaic a r P) (s : Size a c r m) :
    goodAt a c off P x ↔
    (Check m r x ∧ window a m x P%2=0) ∨
    (2*a≤x ∧ P x ∧ ¬cut a c P x (2*a) ∧ parity a m r (cut a c P x)) := by
  have := s.am; have := s.m3
  constructor
  · intro w
    by_cases h : x<a
    · have d := g.floor.spine s h w
      exact .inl ⟨d,(checkMove s g.floor d).mp w⟩
    by_cases k : x<2*a
    · have := g.floor.limb s (by omega) k w
      subst x
      exact False.elim ((g.floor.gate s g.gap).right.block w)
    exact .inr ⟨by omega,w.1,((g.stay c (by omega : 2*a≤x)).classify s).mp w.2⟩
  rintro (⟨d,p⟩|⟨k,v,j⟩)
  · exact stackWin s g.floor d p
  exact ⟨v,((g.stay c k).classify s).mpr j⟩
#print axioms Mosaic.classify
#print axioms Mosaic.moves

end
end Layers.Ray
