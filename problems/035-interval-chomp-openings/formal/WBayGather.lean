import WBayTape
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem accounted (s : Size a p n g) (b : arena a p n g x) :
    ∃ i d, Spot a p n g u i d ∧ x=d.x := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  unfold arena at b
  have div : x=p ∨ x=p+1 ∨ x=p+2 ∨ (p+3≤x ∧ x<p+n) ∨
    x=a-3 ∨ x=a-3+1 ∨ x=a-3+2 ∨ (a≤x ∧ x<a+p) ∨
    (a+p≤x ∧ x<a+p+n) ∨ (a+p+n≤x ∧ x<a+p+(g-3)) ∨
    x=a+p+(g-3) ∨ x=a+p+(g-1) ∨ (2*a-p-3≤x ∧ x<2*a-3) ∨
    x=2*a-3 ∨ x=2*a-3+1 ∨ x=2*a-3+2 ∨ (2*a≤x ∧ x<2*a+p) ∨
    (2*a+p≤x ∧ x<2*a+p+n) ∨ (2*a+p+n≤x ∧ x<2*a+p+(g-3)) ∨ x=2*a+p+(g-3) := by omega
  rcases div with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · exact ⟨_,_,.A,d⟩
  · exact ⟨_,_,.B,d⟩
  · exact ⟨_,_,.C,d⟩
  · exact ⟨_,_,.R (i:=x-p) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.H,d⟩
  · exact ⟨_,_,.I,d⟩
  · exact ⟨_,_,.N,d⟩
  · exact ⟨_,_,.W (i:=x-a) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.U (i:=x-(a+p)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.V (i:=x-(a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.L,d⟩
  · exact ⟨_,_,.J,d⟩
  · exact ⟨_,_,.F (i:=x-(2*a-p-3)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.D,d⟩
  · exact ⟨_,_,.G,d⟩
  · exact ⟨_,_,.K,d⟩
  · exact ⟨_,_,.E (i:=x-2*a) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.T (i:=x-(2*a+p)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.Q (i:=x-(2*a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.Y,d⟩
#print axioms accounted
end
end Current.Wide.Bay

