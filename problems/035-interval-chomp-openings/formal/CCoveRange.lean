import CCoveSlots
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem accounted (s : Size a p n g) (t j : Nat) (b : canvas a p n x) :
    ∃ i d, Spot a p n g t j i d ∧ x=d.x := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  unfold canvas at b
  have div : (x<p) ∨ x=p ∨ x=p+1 ∨ (p+2≤x ∧ x<p+n) ∨
    x=a-3 ∨ x=a-2 ∨ x=a-1 ∨ (a≤x ∧ x<a+p) ∨ x=a+p ∨ x=a+p+1 ∨
    (a+p+2≤x ∧ x<a+p+n) ∨ (a+p+n≤x ∧ x<a+p+g) ∨
    (2*a-p-3≤x ∧ x<2*a-3) ∨ x=2*a-3 ∨ x=2*a-2 ∨
    x=3*a-p-4 ∨ (3*a-p-3≤x ∧ x<3*a-3) ∨ x=3*a-3 ∨ x=3*a-2 := by omega
  rcases div with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · exact ⟨_,_,.X d,rfl⟩
  · exact ⟨_,_,.Y,d⟩
  · exact ⟨_,_,.Z,d⟩
  · exact ⟨_,_,.R (i:=x-p) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.A,d⟩
  · exact ⟨_,_,.B,d⟩
  · exact ⟨_,_,.C,d⟩
  · exact ⟨_,_,.W (i:=x-a) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.H,d⟩
  · exact ⟨_,_,.K,d⟩
  · exact ⟨_,_,.U (i:=x-(a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.V (i:=x-(a+p)) (by omega) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.F (i:=x-(2*a-p-3)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.D,d⟩
  · exact ⟨_,_,.G,d⟩
  · exact ⟨_,_,.M,d⟩
  · exact ⟨_,_,.T (i:=x-(3*a-p-3)) (by omega),by simp only;omega⟩
  · exact ⟨_,_,.I,d⟩
  · exact ⟨_,_,.J,d⟩

inductive Layout (a p n g t j : Nat) : Nat → List Ink → Prop
| stop : Layout a p n g t j (n+g+8+4*p) []
| add {r : Nat} {d : Ink} {l : List Ink} : Spot a p n g t j r d →
    Layout a p n g t j (r+1) l → Layout a p n g t j r (d::l)

theorem Layout.entry {d} (m : Layout a p n g t j i l) (u : d∈l) :
    ∃ k, Spot a p n g t j k d ∧ i≤k := by
  induction m with
  | stop => contradiction
  | add b w ih =>
    rcases List.mem_cons.mp u with rfl|q
    · exact ⟨_,b,Nat.le_refl _⟩
    obtain ⟨r,t,s⟩ := ih q
    exact ⟨r,t,by omega⟩
#print axioms accounted
end
end Current.Cove
