import GEdgeLoss
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure ReadyG (a c r d m : Nat) (P : Board) : Prop where
  full : Full a c d P
  west : ∀ j, j<m-1 → T a P j
  east : ∀ j, r≤j → j<a → T a P j

theorem ReadyG.edge (g : F a c r d m s) (f : ReadyG a c r d m P)
    (e : d=2*m) :
    win a c d m P (m-1) ↔ cs a P 0 (m-1)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have q := Edge.first g f.full e
  have z : flank a m (cut a c P (m-1))=m-1 := by
    unfold flank
    rw [popfull (by
      intro z l h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact ⟨f.west _ (by omega),by unfold D; omega⟩)]
    omega
  have u : pop (cut a c P (m-1)) (2*a-1) (2*a+m-1)=1+cs a P 0 (m-1) := by
    rw [Gap.add _ (j:=2*a) (by omega) (by omega)]
    have p : cut a c P (m-1) (2*a-1) := by
      refine ⟨?_,by unfold D; omega⟩
      rw [show 2*a-1=a+(a-1) by omega]; exact f.east _ (by omega) (by omega)
    rw [popSingle (by omega) (by omega) p (fun _ l h _=>by omega)]
    unfold cs C
    rw [←offsetPop,Nat.add_zero,show 2*a+(m-1)=2*a+m-1 by omega]
    exact congrArg (1+·) (popEq (fun _ l h=>and_iff_left (by unfold D; omega)))
  rw [win,goodAt,and_iff_right (headA g f.full (by omega)),←show lost a c d m
    (cut a c P (m-1)) ↔ Loss a c (bell d m) (cut a c P (m-1)) from Iff.rfl,
    q.result g,z,u]; omega

def choose (a r d m : Nat) (P : Board) (i : Nat) :=
  (i=a-2 ∧ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0) ∨
  (i=m-1 ∧ d=2*m ∧ cs a P 0 (m-1)%2=1) ∨
  (m≤i ∧ i≤d+1 ∧ bs a P 0 i%2=0 ∧ cs a P (i-m) i%2=0)

theorem chooseA (g : F a c r d m s) (f : ReadyG a c r d m P)
    (l : x<a) : win a c d m P x ↔ choose a r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have mid := middleEnd g f.full f.west (fun j h u=>f.east j h (by omega))
  have k (x) (h : m≤x) (u : x≤d+1) : win a c d m P x ↔
      bs a P 0 x%2=0 ∧ cs a P (x-m) x%2=0 := by
    rw [show x-m=x+1-c by omega]; exact late g f.full (by omega) u
  constructor
  · intro p
    rcases f.full.1 _ p.1 with j|j
    · by_cases y : m≤x
      · exact .inr (.inr ⟨y,by omega,(k x y (by omega)).mp p⟩)
      by_cases e : x=m-1 ∧ d=2*m
      · obtain ⟨rfl,z⟩ := e
        exact .inr (.inl ⟨rfl,z,(f.edge g z).mp p⟩)
      by_cases u : x=0
      · subst x
        have t := (zero g f.full).mp p
        unfold bs at t
        rw [popfull f.east] at t; omega
      exact False.elim ((recursion.mp p.2).2 ⟨_,shortPair g f.full (by omega)
        (by omega) (by omega) (fun _ h=>f.west _ (by omega)) (fun _ h=>f.east _ (by omega))⟩)
    by_cases u : x=a-2
    · subst x; exact .inl ⟨rfl,mid.mp p⟩
    exact False.elim ((recursion.mp p.2).2 ⟨_,outside g f.full (f.west 0 (by omega))
      (fun _ h v=>f.east _ (by omega) (by omega)) (by omega)⟩)
  rintro (⟨rfl,u⟩|⟨rfl,e,u⟩|⟨h,u,p⟩)
  · exact mid.mpr u
  · exact (f.edge g e).mpr u
  exact (k x h u).mpr p

#print axioms chooseA

end
end EvenG
