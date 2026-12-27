import NearLineMiddlePassIndexPeak
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem ZoneGate (g : Zone a c P) : Gate a c P :=
  ⟨g.toFrame,g.C,fun _ l t _=>g.fourth _ l t⟩

theorem fullStamp (s : Size a c) (g : full a c P) : Stamp a c P 31 := by
  have := s.width;have := s.offset
  apply stampIff.mpr;intro b
  have := atBound s b
  exact iff_of_true (g.2.1 _ (by omega) (.inr (by omega))) (by cases b <;> rfl)

theorem afterStamp {b : Bool} (s : Size a c) (g : After a c b P) :
    Stamp a c P (if b then 29 else 23) := by
  have := s.width;have := s.offset
  have h : Stamp a c (first a c) 31 :=
    fullStamp s ⟨fun _ p=>p,fun _ _ p=>p,fun _ _ _ p _=>p⟩
  have v : Stamp a c (cut a c (first a c) (move a b)) (if b then 29 else 23) := by
    cases b
    · exact h.after s .o rfl
    exact h.after s .y rfl
  exact v.preserves (fun _ _ _ _=>g.base _ (by omega))

theorem Gate.pick (s : Size a c) (g : Gate a c P) (r : Wide a c i) :
    P (2*a+i) := by
  have := s.width; have := s.offset; have := r.2.1
  exact g.row _ (by omega) (by omega)

theorem Gate.pass (s : Size a c) (g : Gate a c P) (r : Wide a c i)
    (d : Stamp a c P n) (law : Law a c i n) :
    goodAt a c off P (2*a+i) ↔ pop P (4*a+(i-(c-1))) (4*a+i)%2=0 := by
  have := s.width;have := s.offset;have := r.2.1
  have t := g.wide s r;have y := d.wide s r
  rw [←Gate.total (P:=P) s r]
  refine ⟨fun w=>?_,fun h=>⟨g.pick s r,law ⟨t.1,t.2,y,h⟩⟩⟩
  by_cases e : E a (cut a c P (2*a+i))%2=0
  · exact e
  obtain ⟨z,j,v,p⟩ := popPoint (show E a (cut a c P (2*a+i))≠0 by omega)
  have m := Live.play s t (.inr (.inr j))
  have cnt : E a (duo a c P (2*a+i) z)+1=E a (cut a c P (2*a+i)) :=
    dPop (by omega) j v p
  exact False.elim ((recursion.mp w.2).2 ⟨z,p,law (P:=duo a c P (2*a+i) z)
    ⟨m.1,m.2,y.cutE s j,by omega⟩⟩)

theorem Gate.link (s : Size a c) (g : Gate a c P) (r : Wide a c i)
    (d : Stamp a c P n) (b : Flag) (u : cleared n m b)
    (law : Law a c i m)
    (e : E a (duo a c P (2*a+i) (atPoint a c b))%2=0) :
    Loss a c off (duo a c P (2*a+i) (atPoint a c b)) :=
  let h := Live.play s (g.wide s r) (atBound s b).2.2
  law ⟨h.1,h.2,(d.wide s r).after s b u,e⟩

theorem Gate.free (s : Size a c) (g : Gate a c P) (r : Wide a c i)
    (d : Stamp a c P n) (b : Flag) (u : cleared n m b)
    (v : on m .p=false) (law : Law a c i m) :
    Loss a c off (duo a c P (2*a+i) (atPoint a c b)) := by
  apply g.link s r d b u law
  have k := Live.play s (g.wide s r) (atBound s b).2.2
  have h := k.1.flat s (((d.wide s r).after s b u).not .p v)
  unfold duo;rw [h]

theorem high (s : Size a c) : Wide a c (a-4) := by
  have := s.width;have := s.offset;have := s.odd;unfold Wide k;omega
#print axioms Gate.pass

end
end NearPass.Index
