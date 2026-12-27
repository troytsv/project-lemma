import WPeakSlots
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem accounted (s : Size a p n g) (b : canvas a p n x) :
    ∃ i d, Spot a p n g i d ∧ x=d.x := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  unfold canvas at b
  have div : x<p ∨ (p≤x ∧ x<p+4) ∨ (p+4≤x ∧ x<p+(p+3)) ∨ (p+(p+3)≤x ∧ x<p+n) ∨
    x=a-3 ∨ x=a-2 ∨ x=a-1 ∨ (a≤x ∧ x<a+p-1) ∨ x=a+p-1 ∨
    (a+p≤x ∧ x<a+p+4) ∨ (a+p+4≤x ∧ x<a+p+(p+3)) ∨
    (a+p+(p+3)≤x ∧ x<a+p+n) ∨ (a+p+n≤x ∧ x<a+p+g) ∨
    (2*a-p-3≤x ∧ x<2*a-3) ∨ (2*a-3≤x ∧ x<2*a) ∨ (2*a≤x ∧ x<2*a+p-1) ∨
    (3*a-4≤x ∧ x<3*a) ∨ (3*a≤x ∧ x<3*a+p-1) := by omega
  rcases div with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · exact ⟨_,_,.X d,rfl⟩
  · exact ⟨_,_,.R0 (i:=x-p) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.R (i:=x-(p+4)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.L (i:=x-p) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.A,d⟩
  · exact ⟨_,_,.B,d⟩
  · exact ⟨_,_,.C,d⟩
  · exact ⟨_,_,.W (i:=x-a) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.Z,d⟩
  · exact ⟨_,_,.U0 (i:=x-(a+p)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.U (i:=x-(a+p+4)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.M (i:=x-(a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.V (i:=x-(a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.F (i:=x-(2*a-p-3)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.E0 (i:=x-(2*a-3)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.E (i:=x-2*a) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.T0 (i:=x-(3*a-4)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.T (i:=x-3*a) (by omega),by simp only;omega⟩

inductive Layout (a p n g : Nat) : Nat → List Ink → Prop
| stop : Layout a p n g (5*p+8+n+g) []
| add {r : Nat} {d : Ink} {l : List Ink} : Spot a p n g r d →
    Layout a p n g (r+1) l → Layout a p n g r (d::l)

theorem Layout.entry {d} (m : Layout a p n g i l) (u : d∈l) :
    ∃ k, Spot a p n g k d ∧ i≤k := by
  induction m with
  | stop => contradiction
  | add b w ih =>
    rcases List.mem_cons.mp u with rfl|q
    · exact ⟨_,b,Nat.le_refl _⟩
    obtain ⟨r,t,s⟩ := ih q
    exact ⟨r,t,by omega⟩
#print axioms accounted
end
end Current.Wide.Peak

