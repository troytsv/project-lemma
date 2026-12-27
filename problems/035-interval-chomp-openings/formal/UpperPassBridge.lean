import UpperPassOutside
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

open CheckGame Five

theorem childMem : y∈children z ↔ ∃ i, i<21 ∧ z.testBit i ∧ deletion z i=y := by
  simp only [children,List.mem_filterMap,List.mem_range]
  exact exists_congr fun _ => and_congr_right fun _ => by split <;> simp_all

theorem gameCode (s : Band a c k m P) (f : Pass a c) (b : Code a k m P z) (v : Known labels z) :
    Lose a c P ↔ label labels z=1 := by
  induction d : count P (4*a) using Nat.strongRecOn generalizing z P with
  | ind _ ih =>
    have := s.s.arith
    have law := rule certified v
    have lt (x) (p : P x) : x<4*a := by have := s.roof p; omega
    have next (x i) (p : P x) (l : i<21) (t : slot a k m i x) (r : z.testBit i) :
        Lose a c (cut a c P x) ↔ label labels (deletion z i)=1 := by
      have known := (law.1 _ (childMem.mpr ⟨i,l,r,rfl⟩)).2
      exact ih _ (d ▸ dropSize a c p (4*a) (lt _ p)) (s.take t) (b.delete s.s t p r) known rfl
    constructor
    · intro loss
      apply law.2.mpr
      constructor
      · exact fun p => out (s.marked f ((codeFlag b s).mp p)) loss
      intro y hy q
      obtain ⟨i,l,r,rfl⟩ := childMem.mp hy
      obtain ⟨x,t,p⟩ := b.move l r
      exact out (Play.pick p ((next _ _ p l t r).mpr q)) loss
    intro win
    obtain ⟨calm,all⟩ := law.2.mp win
    refine .all s.toBase.safe ?_
    intro x p
    have mirror (y) (q : cut a c P x y) (g : Band a c k m (duo a c P x y))
        (t : Code a k m (duo a c P x y) z) : Lose a c (duo a c P x y) :=
      (ih _ (Nat.lt_trans (dropSize a c q (4*a) (lt _ q.1)) (d ▸ dropSize a c p _ (lt _ p))) g t v rfl).mpr win
    by_cases sl : ∃ i, i<21 ∧ slot a k m i x
    · obtain ⟨i,l,t⟩ := sl
      by_cases live : z.testBit i
      · apply (total (cutBound ..)).resolve_right
        intro bad
        exact all _ (childMem.mpr ⟨i,l,live,rfl⟩) ((next _ _ p l t live).mp bad)
      obtain ⟨y,u,q,k⟩ := b.twice s.s t p live
      exact .pick q (mirror y q ((s.take t).take u) k)
    exact s.external f (mt (codeFlag b s).mpr calm) b p sl mirror

#print axioms gameCode

end
end UpperPass
