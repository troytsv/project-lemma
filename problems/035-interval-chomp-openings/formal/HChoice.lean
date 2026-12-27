import HEvenClear
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def choiceX (a d m : Nat) (P : Board) (i : Nat) :=
  ((P a ∧ i%2=1 ∧ (Rn d m P + if i=1 then 1 else 0)%2=0) ∨
    (¬P a ∧ 2≤i ∧ i%2=0 ∧ Rn d m P%2=0)) ∧ spanT a m i P%2=0

theorem xMoves (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m) :
    goodAt a c (clue a m) P i ↔ choiceX a d m P i := by
  unfold choiceX
  by_cases w : P a
  · by_cases o : i%2=1
    · rw [oddX g f w h o]; simp only [w,o,true_and,not_true_eq_false,false_and,or_false]
    have e := invalidX g f h (z:=0) (by omega) (iff_of_true w rfl) (by omega)
    exact iff_of_false (fun t=>(recursion.mp t.2).1 e)
      (fun y=>y.1.elim (fun z=>o z.2.1) (fun z=>z.1 w))
  by_cases o : 2≤i ∧ i%2=0
  · rw [evenX g f w h o.1 o.2]
    simp only [w,o.1,o.2,true_and,not_false_eq_true,false_and,false_or]
  have e := invalidX g f h (z:=1) (by omega) (iff_of_false w (by decide)) (by omega)
  exact iff_of_false (fun t=>(recursion.mp t.2).1 e)
    (fun y=>y.1.elim (fun z=>w z.1) (fun z=>o ⟨z.2.1,z.2.2.1⟩))

theorem crownMove (g : FieldG a c r d m s) (f : Crown a c d m P) (l : m<x) :
    Crown a c d m (cut a c P x) ↔ x≠a-1 ∧ (x≤a ∨ a+m<x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · intro w; refine ⟨fun e=>w.pin.2 (.inl e),?_⟩
    by_cases k : x≤a
    · exact .inl k
    right; apply Nat.lt_of_not_ge; intro h
    exact (w.band (x-a) (by omega) (by omega)).2 (.inl (by omega))
  rintro ⟨e,t⟩
  by_cases b : x≤a
  · refine ⟨f.row.cutAt (by omega),fun j h=>(before (by omega)).mpr (f.full j h),
      ⟨f.pin,by unfold D; omega⟩,?_⟩
    intro j k h
    exact ⟨f.band j k h,by unfold D; omega⟩
  exact crownRight g f (by omega) (by omega)

end
end EvenH
