import GXSecond
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Crest.lock (g : F a c r d m s) (b : Crest a c r d m P)
    (l : r+1≤x) (h : x<a+(m-2)) : wake a d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let t := if x<a then 1 else m-2
  have e : 1≤t ∧ t≤m-2 ∧ t%2=1 ∧ a+t-m≤x ∧ x<a+t := by unfold t; split <;> omega
  refine damage g b.free (by omega) e.1 (b.full _ l h) (by omega) (by omega) ?_ ?_
  · rw [leadFull b.head (by omega)]; omega
  unfold swath; rw [popfull (fun y v u=>b.full _ (by omega) (by omega))]; omega

theorem Wash.lock (g : F a c r d m s) (b : Wash a c r d m i P)
    (l : shelf r i≤x) (h : x<a+i) (w : i%2=0) : wake a d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  let t := if i=0 then 2 else if x<a then 1 else m-1
  have e : 1≤t ∧ t<m ∧ (i≠0 ∨ 2≤t) ∧ a+t-m≤x ∧ x<a+t ∧
      ((i<t ∧ t%2=0) ∨ (t≤i ∧ t%2=1)) := by
    unfold t; unfold shelf at l; split <;> try split
    all_goals split at l <;> omega
  refine damage g b.free e.2.1 e.1 (b.full _ l h) (by omega) (by omega) ?_ ?_
  · have z := b.leadCount g e.2.1
    split at z <;> omega
  rw [b.lowerCount g e.1 e.2.1 e.2.2.1]; omega

theorem Wash.freeMove (g : F a c r d m s) (b : Wash a c r d m i P)
    (w : i%2=0) (v : goodAt a c (wake a d m) P x) :
    span (2*m-2) (shelf r i) x ∨ span (2*a-m+i) (2*a+i) x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := (recursion.mp v.2).1
  have t := b.front.1 x v.1
  unfold coast at t
  have := b.cap x v.1
  by_cases e : x<m-2
  · exact False.elim (z (b.pair g e v.1))
  by_cases e : shelf r i≤x ∧ x<a+i
  · exact False.elim (z (b.lock g e.1 e.2 w))
  unfold span; omega
end
end EvenG
