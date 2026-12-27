import GListB
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem bothB (g : F a c r d m s) (k : Stock a c d m P) (h : x<2*a) :
    win a c d m P x ↔
      (x=a-2 ∧ cs a P (r-2) (a-2)%2=0) ∨
      (∃ i, x=a+i ∧ selectB a r d m P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases w : x<a
  · rw [k.check g w,or_iff_left (by rintro ⟨i,e,_⟩; omega)]
  rw [or_iff_right (fun y=>by have := y.1; omega)]
  constructor
  · intro q
    exact ⟨x-a,by omega,(EvenG.listB g k (i:=x-a) (by omega)).mp
      (by rw [show a+(x-a)=x by omega]; exact q)⟩
  rintro ⟨i,rfl,p⟩
  exact (EvenG.listB g k (by omega)).mpr p

theorem Dcount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    ds a (reduced a c d P) l u=pop P (8*a-2*c+3*a+l) (8*a-2*c+3*a+u) := by
  rw [offsetPop]
  unfold ds E3; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (3*a+z) from .inr (by omega)),Nat.add_assoc]

theorem zeroCount (_g : F a c r d m s) (P : Board) :
    bit (reduced a c d P) (2*a)=pop P (8*a-2*c+2*a) (8*a-2*c+2*a+1) := by
  rw [bitPop]
  have j : reduced a c d P (2*a) ↔ P (8*a-2*c+2*a) :=
    ⟨fun y=>y.2,fun y=>⟨.inr (by omega),y⟩⟩
  by_cases h : P (8*a-2*c+2*a)
  · exact (bit1 (j.mpr h)).trans (bit1 h).symm
  exact (bit0 (mt j.mp h)).trans (bit0 h).symm

end
end EvenG
