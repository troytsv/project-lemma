import CrestPassForkLow
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


variable {l r : Nat}

theorem endPt (p : pop P l r ≠ 0) :
    ∃ j, l≤j ∧ j<r ∧ P j ∧ ∀ x, j<x → x<r → ¬P x := by
  induction r with
  | zero => exact False.elim (p (pop0 (by intros;omega)))
  | succ r ih =>
    have l' : l≤r:=by
      apply Nat.le_of_not_gt;intro z;exact p (pop0 (by intros;omega))
    by_cases d : P r
    · exact ⟨r,by omega,by omega,d,by intros;omega⟩
    rw [grow _ l',bit0 d,Nat.add_zero] at p
    obtain ⟨j,v,w,g,h⟩:=ih p
    refine ⟨j,v,by omega,g,?_⟩
    intro x t u
    by_cases b : x=r
    · subst x;exact d
    exact h _ t (by omega)

def uniform (P : Board) (l r x y : Nat) :=
  ∀ j, l≤j → j≤r → pop P l j%2=0 → (x<j ↔ y<j)

theorem neighbor (p : P x) (b : l≤x) (u : x<r) (e : pop P l r%2=0) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ x≠y ∧ uniform P l r x y := by
  by_cases w : pop P l x%2=0
  · have h : pop P (x+1) r≠0 := by
      rw [Rim.popAdd _ (j:=x+1) (by omega) (by omega),grow _ b,bit1 p] at e;omega
    obtain ⟨y,a',t,q,z⟩:=popMin h
    refine ⟨_,by omega,t,q,by omega,?_⟩
    intro j l' u' v
    by_cases d : x<j ∧ j≤y
    · rw [Rim.popAdd _ (j:=x+1) (by omega) (by omega),grow _ b,bit1 p,
        pop0 (l:=x+1) (by intro i l u;exact z _ l (by omega))] at v;omega
    omega
  obtain ⟨y,a',t,q,z⟩:=endPt (P:=P) (l:=l) (r:=x) (by omega)
  refine ⟨_,a',by omega,q,by omega,?_⟩
  intro j l' u' v
  by_cases d : y<j ∧ j≤x
  · rw [Rim.popAdd _ (j:=j) l' (by omega),pop0 (l:=j)
      (by intro i l u;exact z _ (by omega) u)] at w;omega
  omega

theorem keepLeft (p : P x) (q : P y) (d : x≠y)
    (l₁ : l≤x) (l₂ : l≤y) (u₁ : r≤x+a) (u₂ : r≤y+a)
    (f : x<r ↔ y<r) (e : pop P l r%2=0) :
    pop (duo a c P x y) l r%2=0 := by
  by_cases b : x<r
  · have :=dropTwo (a:=a) (c:=c) p q d l₁ b l₂ (f.mp b) u₁ u₂;omega
  rw [popEq (Q:=P) (by intro j l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact e

theorem keepRight (p : P x) (q : P y) (d : x≠y)
    (l₁ : x<r) (l₂ : y<r) (u₁ : r≤x+a) (u₂ : r≤y+a)
    (f : x<l ↔ y<l) (e : pop P l r%2=0) :
    pop (duo a c P x y) l r%2=0 := by
  by_cases b : l≤x
  · have :=dropTwo (a:=a) (c:=c) p q d b l₁ (by omega : l≤y) l₂ u₁ u₂;omega
  rw [popEq (Q:=P) (by intro j l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact e

#print axioms neighbor
end Fork

end
end Screen.DuoPass.FifthHigh
