import GXIsland
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- The first row of the island has four more ordinary sites than at H. -/
structure Shape (a c r d m : Nat) : Prop extends Range a c r where
  len : d+2*m=a+4
  wideI : 4*m+2≤a
  big : 5≤m
  even : a%2=0
  par : m%2=1
  step : m+1=c

theorem shape (p : EvenCut.Size a c) :
    Shape a c (a+1-c) (a+6-2*c) (c-1) := by
  have := p.offset; have := p.wide; have := p.cEven
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,p.aEven,by omega,by omega⟩

abbrev Row (a c d : Nat) := Front a c (hole d (a-1)) 0
abbrev Ready (a c d : Nat) := Front a c (hole d (a-1)) a
abbrev lose (a c : Nat) := Loss a c off
abbrev win (a c : Nat) := goodAt a c off
abbrev above (a : Nat) (P : Board) := pop P a (2*a)

theorem Ready.row (h : Ready a c d P) : Row a c d P :=
  ⟨h.1,fun _ v=>h.2.1 _ (by omega),h.2.2⟩

theorem Row.next (f : Row a c d P) (x) : Row a c d (cut a c P x) :=
  f.cutAt (Nat.zero_le _)

theorem Ready.count (g : Shape a c r d m) (f : Ready a c d P) : bot a P=d+1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  unfold bot
  rw [Gap.add _ (j:=d) (by omega) (by omega),
    Gap.add _ (l:=d) (r:=a) (j:=a-1) (by omega) (by omega),
    popfull (fun _ _ v=>f.2.1 _ (by omega) (.inl v)),
    pop0 (by intro z l h p; have := f.1 z p; unfold hole at this; omega),
    popfull (fun _ l h=>f.2.1 _ h (.inr l))]
  omega

theorem under (h : a≤x) : bot a (cut a c P x)=bot a P :=
  popEq (fun _ _ _=>before (by omega))

theorem deny (f : lose a c P) (w : win a c P x) : False :=
  (recursion.mp f).2 ⟨_,w⟩

theorem bare (u : ∀ z, P z → z<a) : lose a c P ↔ bot a P%2=0 := by
  induction e : bot a P using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (z) (p : P z) : lose a c (cut a c P z) ↔ bot a P%2=1 := by
      have h := bd (u _ p) p c
      have w := ih _ (show bot a (cut a c P z)<n by omega) (fun y q=>u y q.1) rfl
      rw [w]; omega
    rw [lose,recursion]
    constructor
    · intro w; apply Classical.byContradiction; intro l
      obtain ⟨x,_,_,p⟩ := popPoint (show bot a P ≠0 by omega)
      exact w.2 ⟨x,p,(step x p).mpr (by omega)⟩
    rintro h
    exact ⟨fun y=>y,fun ⟨x,p,t⟩=>by have := (step x p).mp t; omega⟩
end
end Isle
