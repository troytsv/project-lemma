import IZ
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def ruleA (a d m : Nat) (P : Board) (i : Nat) :=
  (1≤i ∧ i<m ∧ short a P i) ∨
  (m≤i ∧ i<d ∧ bs a P 0 i%2=0 ∧ cs a P (i-m) i%2=0)

structure Anchored (a c r d : Nat) (P : Board) : Prop where
  front : Ready a c d P
  side : stripe a r P
  fixed : P a

theorem Anchored.rule (g : Shape a c r d m) (k : Anchored a c r d P) (u : i<a) :
    win a c P i ↔ ruleA a d m P i := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have f := k.front
  by_cases l : i=0
  · subst i
    rw [f.zero g]
    unfold ruleA bs; rw [popfull k.side]; omega
  by_cases h : i<m
  · rw [f.shortMove g k.side k.fixed (by omega) h,ruleA]
    exact ⟨fun t=>.inl ⟨by omega,h,t⟩,fun t=>(t.resolve_right (by intro w; have := w.1; omega)).2.2⟩
  by_cases t : i<d
  · rw [f.late g (by omega) t,ruleA]; omega
  refine iff_of_false (fun w=>?_) (by unfold ruleA; omega)
  have := f.1 _ w.1; unfold hole at this
  have s : i=a-1 := by omega
  subst i; exact deny w.2 (f.lastReply g k.side k.fixed)

def underA (a c : Nat) (P : Board) := ∃ x, x<a ∧ win a c P x

theorem Anchored.drop (g : Shape a c r d m) (k : Anchored a c r d P)
    (h : a≤x) (p : P x) (e : x=a ∨ a+r≤x ∧ x<2*a) :
    underA a c (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  rcases e with rfl|⟨l,u⟩
  · refine ⟨1,by omega,Ready.westGone g (k.front.cutAt h) ?_ (fun v=>v.2 (.inl rfl))⟩
    intro j v w; exact ⟨k.side _ v w,by unfold D; omega⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨0,by omega,(Ready.zero g (k.front.cutAt h)).mpr ?_⟩
  have v := popDrop (Q:=T a (cut a c P (a+j))) (l:=r) (r:=a) (x:=j)
    (by omega) (by omega) (k.side _ (by omega) (by omega)) (fun _ _ w=>topMove (by omega) w)
  rw [popfull k.side] at v; unfold bs; omega

#print axioms Anchored.rule
#print axioms Anchored.drop
end
end Isle
