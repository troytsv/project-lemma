import NearLineMiddlePassRecursion
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c : Nat} {P : Board} {y : Bool}

def firstMask (y : Bool) (w : Word) :=
  if y then (!w 0 && w 5) || (w 0 && !w 5 && !w 6)
  else (!w 0 && w 5 && (w 1 == w 2)) ||
    (w 0 && (((w 1 == w 2) && !w 5 && !w 6 && (w 7 == w 8)) ||
      ((w 1 != w 2) && (w 5 != w 6) && !w 7 && !w 8)))

theorem first_read (y : Bool) (w : Word) (h : ok y w) (u : w 3) (v : w 4) :
    listed y w ↔ firstMask y w := by
  have test : ∀ y a b c f g h i : Bool, let t := pack a b c true true f g h i
      ok y t → (listed y t ↔ firstMask y t) := by decide +kernel
  have r : pack (w 0) (w 1) (w 2) true true (w 5) (w 6) (w 7) (w 8) = w := by
    funext ⟨j,k⟩
    match j with
    | 0 | 1 | 2 | 5 | 6 | 7 | 8 => rfl
    | 3 => exact u.symm
    | 4 => exact v.symm
    | _+9 => omega
  have g := test y (w 0) (w 1) (w 2) (w 5) (w 6) (w 7) (w 8)
  dsimp only at g
  rw [r] at g
  exact g h

theorem frozen (s : Size a c) (r : Replies a c) (h : top a c P) (y : Bool) :
    goodAt a c off P (move a y) ↔ firstMask y (read a (cut a c P (move a y))) := by
  have := s.width; have := s.offset
  have m : P (move a y) := h.1.2.1 _ (by unfold move;split <;> omega)
    (.inr (by unfold move;split <;> omega))
  have k := enters s h y
  have g : ∀ i : Fin 9, 3≤i.val → i.val≤4 → read a (cut a c P (move a y)) i := by
    intro i l u
    rw [read_true]
    have e : 5*a-6≤point a i ∧ point a i<5*a-4 := by unfold point;split <;> omega
    exact ⟨onStrip s h (by omega) e.2, by unfold D move;split <;> omega⟩
  rw [goodAt,and_iff_right m,solved s r k]
  exact first_read _ _ (clips s k) (g 3 (by decide) (by decide)) (g 4 (by decide) (by decide))

theorem slideAt (s : Size a c) (i : Nat) (u : i≤2 ∨ a-1≤i) :
    slide (4*a-3) (second a c) P i ↔ P (4*a-3+i) := by
  have := s.width; have := s.offset
  have v : second a c i := by unfold second hole; omega
  exact and_iff_right v

theorem diff (x y : Bool) : (x != y) ↔ (x ↔ ¬y) := by cases x <;> cases y <;> decide

theorem same (x y : Bool) : (x == y) ↔ (x ↔ y) := by cases x <;> cases y <;> decide

theorem fanLaw (s : Size a c) (r : Replies a c) (h : top a c P) :
    (goodAt a c off P (move a true) ∨ goodAt a c off P (move a false)) ↔
      fan a (slide (4*a-3) (second a c) P) := by
  have := s.width; have := s.offset
  rw [frozen s r h,frozen s r h,fan,slideAt s _ (by omega),slideAt s _ (by omega),
    slideAt s _ (by omega),slideAt s _ (by omega),slideAt s _ (by omega),slideAt s _ (by omega),slideAt s _ (by omega)]
  simp only [firstMask, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    boolNot,diff,same,read_true]
  have keep (y : Bool) (i : Fin 9) (lo : i.val=0 ∨ i.val=5 ∨ i.val=6 ∨ y=false) :
      cut a c P (move a y) (point a i) ↔ P (point a i) := by
    refine and_iff_left ?_
    unfold D move point
    cases y <;> simp at lo ⊢ <;> split <;> omega
  rw [keep true 5 (by decide),keep true 0 (by decide),keep true 6 (by decide),keep false 5 (by decide),
    keep false 0 (by decide),keep false 1 (by decide),keep false 2 (by decide),
    keep false 6 (by decide),keep false 7 (by decide),keep false 8 (by decide)]
  have e : point a 5=4*a-3+(a-1) := by unfold point; split <;> omega
  have f : point a 6=4*a-3+a := by unfold point; split <;> omega
  have g : point a 7=4*a-3+(a+1) := by unfold point; split <;> omega
  have i : point a 8=4*a-3+(a+2) := by unfold point; split <;> omega
  have z : point a 0=4*a-3+0 := rfl
  have j : point a 1=4*a-3+1 := by unfold point;split <;> omega
  have k : point a 2=4*a-3+2 := by unfold point;split <;> omega
  rw [e,f,g,i,z,j,k]
  grind only

#print axioms fanLaw
end
end NearPass
