import IMiniLoss
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Shape.frame (g : Shape a c r d m) : Frame a c r (d-4) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  exact ⟨g.toRange,by omega,by omega,by omega,g.even,by omega⟩

structure Pocket (a c r d i : Nat) (P : Board) : Prop where
  row : Row a c d P
  two : 1≤i
  early : i<c-1
  keep : ∀ x, x<a → x≠i → hole d (a-1) x → P x
  gap : ¬P i
  level : bot a P%2=0
  ends : ∀ j, j<a → T a P j → j<i ∨ r+i≤j
  cap : ∀ z, P z → z<2*a+i

theorem shortPocket (g : Shape a c r d m) (f : Ready a c d P) (l : 1≤i) (u : i<c-1) :
    Pocket a c r d i (cut a c P i) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine ⟨f.row.next i,l,u,fun x h v p=> (hkeep (by omega) h).mpr ⟨f.2.1 _ h p,v⟩,
    fun w=>w.2 (.inl rfl),(f.first g (i:=i) (by omega)).2,?_,?_⟩
  · intro j h p; have := p.2; unfold D at this; omega
  intro z v; have := v.2; unfold D at this; omega

theorem Pocket.above (s : Pocket a c r d i P) (h : a≤x) : Pocket a c r d i (cut a c P x) := by
  refine ⟨s.row.next x,s.two,s.early,fun y k v q=>(before (by omega)).mpr (s.keep _ k v q),
    fun w=>s.gap w.1,?_,fun j u p=>s.ends j u p.1,fun z p=>s.cap _ p.1⟩
  rw [show bot a (cut a c P x)=bot a P from popEq (fun z _ v=>before (by omega))]
  exact s.level

theorem Pocket.slot (s : Pocket a c r d i P) (_g : Shape a c r d m) (l : a≤x) (p : P x) :
    x<a+i ∨ a+r+i≤x ∧ x<2*a ∨ 2*a≤x ∧ x<2*a+i := by
  by_cases e : 2*a≤x
  · exact .inr (.inr ⟨e,s.cap x p⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have := s.ends j (by omega) p; omega


theorem Pocket.small (g : Shape a c r d m) (f : Pocket a c r d i P)
    (v : x<d) (u : x≠i) : P x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  exact f.keep x (by omega) u (.inl v)

theorem Pocket.peak (g : Shape a c r d m) (f : Pocket a c r d i P) : P (a-1) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early
  exact f.keep _ (by omega) (by omega) (.inr (by omega))
end
end Isle
