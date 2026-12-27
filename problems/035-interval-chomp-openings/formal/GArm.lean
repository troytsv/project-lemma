import GOne
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

variable {bL : Bool}

theorem armNo (g : F a c r d m s) (f : Arm a c r d m bL P)
    (h : armRule a d m bL P) (v : P x) : ¬armRule a d m bL (cut a c P x) := by
  rintro ⟨q,z,w⟩
  obtain ⟨l,u,t⟩ := h
  by_cases e : a≤x
  · have := dropU (c:=c) e (f.lim _ v) v; omega
  have n := bd (Nat.lt_of_not_ge e) v c
  cases bL with
  | false => simp at t w; omega
  | true =>
    by_cases h : x<m-1
    · rw [noTail g h] at w
      have o : shield d m P := by
        by_cases p : bot a P%2=0
        · exact (w.resolve_left (by omega)).2
        exact (t.resolve_left p).2
      have k := popDrop (Q:=cut a c P x) (Nat.zero_le _) h v
        (fun _ _ j=>hkeep (by omega) (by have := g.width; have := g.step; omega))
      rw [bellIff,noTail g h] at q
      rw [bellIff] at l
      have a0 : leftN m P%2≠1 := fun h=>l ⟨h,o⟩
      have a1 : leftN m (cut a c P x)%2≠1 := fun h=>q ⟨h,o⟩
      unfold leftN at *; omega
    rw [sameUpper g f (by omega) (by omega)] at z; omega

theorem armOdd (g : F a c r d m s) (f : Arm a c r d m bL P)
    (l : lost a c d m P) (o : bot a P%2=1) (u : a≤x) (v : P x) :
    bL=true ∧ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := (recursion.mp l).2
  have n := f.lim x v
  cases bL with
  | false =>
    have p : P (d+1) := by
      have t : a+r≤x := f.part _ u v
      exact f.row.2.2 x v _ (.inl (by omega)) (by unfold D; omega)
    have e := bd (a:=a) (by omega) p c
    refine False.elim (w ⟨_,p,(bareG g ?_).mpr ⟨endOff fun h=>h.2 (.inl rfl),by omega⟩⟩)
    intro z h; apply Nat.lt_of_not_ge; intro b
    have t : a+r≤z := f.part z b h.1
    have := f.lim z h.1
    exact h.2 (by unfold D; omega)
  | true =>
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction; intro y
    have p : P 0 := by
      have t : x<a+(m-1) := f.part _ u v
      exact f.row.2.2 x v _ (.inl (by omega)) (by unfold D; omega)
    have e := bd (a:=a) (by omega) p c
    apply w; refine ⟨_,p,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
    · intro z h; apply Nat.lt_of_not_ge; intro b
      have t : z<a+(m-1) := f.part z b h.1
      exact h.2 (by unfold D; omega)
    rw [bellIff,noTail g (by omega)]; exact fun h=>y h.2

end
end EvenG
