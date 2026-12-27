import GClearing
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem cleaner (_g : F a c r d m s) (p : P i) (u : i<a)
    (wide : ∃ j, j<a ∧ j≠i ∧ P j)
    (all : ∀ z, a≤z → P z → D a c i z)
    (safe : ∀ x, x<a → P x → x≠i → ¬bell d m (duo a c P x i)) :
    sweep a c d m P := by
  intro x h t
  by_cases v : x=i
  · subst x
    obtain ⟨j,l,e,k⟩ := wide
    refine ⟨j,l,(hkeep u l).mpr ⟨k,e⟩,by rw [swapped]; exact safe j l k e,?_⟩
    exact fun z q=>Nat.lt_of_not_ge fun w=>q.1.2 (all z w q.1.1)
  refine ⟨i,u,(hkeep h u).mpr ⟨p,Ne.symm v⟩,safe _ h t v,?_⟩
  exact fun z q=>Nat.lt_of_not_ge fun w=>q.2 (all z w q.1.1)

theorem lateSafe (g : F a c r d m s) (f : Full a c d P) (lo : m≤i) (hi : i≤d+1)
    (h : x<a) : ¬bell d m (duo a c (cut a c P i) x 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := duo a c (cut a c P i) x 0
  have e (y : Nat) (l : 1≤y) (t : y≤d+1) : Q y ↔ y≠i ∧ y≠x := by
    unfold Q duo cut D
    rw [and_iff_right (headA g f t)]
    omega
  intro w
  change bell d m Q at w
  have a0 := w.2.1 (m-1) (by omega) (by omega)
  rw [e _ (by omega) (by omega)] at a0
  have u : x=m-1 := by omega
  by_cases j : 2*m<d
  · have v : m+1<d-m := by omega
    by_cases k : i=m
    · exact w.2.1 _ (by omega) v ((e _ (by omega) (by omega)).mpr (by omega))
    exact w.2.1 m (by omega) (by omega) ((e _ (by omega) (by omega)).mpr (by omega))
  have ht := (e (d+1) (by omega) (by omega)).mp w.2.2.2
  have v : pop Q (d-m) (d+1)+1=pop P (d-m) (d+1) := by
    apply popDrop (x:=i) (by omega) (by omega) (headA g f hi)
    intro y l b
    rw [e y (by omega) (by omega),and_iff_right (headA g f (by omega))]
    omega
  rw [popfull (P:=P) (fun y _ b=>headA g f (by omega))] at v
  have zz : pop Q (d-m) (d+1)%2=0 := w.2.2.1; omega

end
end EvenG
