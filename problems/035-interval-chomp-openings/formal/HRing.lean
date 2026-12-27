import HSolo
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- A board following the deletion of W₀. -/
structure Shore (a c d m : Nat) (P : Board) extends Crown a c d m P where
  gone : ¬P a
  stretch : ∀ x, ring d m x → P x
  roof : ∀ x, P x → x<2*a ∨ 3*a-m≤x ∧ x<3*a

def depth (a m : Nat) (P : Board) (i : Nat) := pop P (a+m+1) (a+m+1+i)

theorem Shore.even (g : FieldG a c r d m s) (f : Shore a c d m P) : Rn d m P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Rn; rw [popfull (fun j l u=>f.stretch _ ⟨l,u⟩)]; omega

theorem Shore.stay (g : FieldG a c r d m s) (f : Shore a c d m P)
    (l : a+m<x) : Shore a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨crownRight g f.toCrown (by omega) l,fun t=>f.gone t.1,
    fun j h=>(before (by have := h.2; omega)).mpr (f.stretch _ h),fun y p=>f.roof y p.1⟩

theorem Shore.rMove (g : FieldG a c r d m s) (f : Shore a c d m P)
    (h : ring d m x) : goodAt a c (clue a m) P x ↔ depth a m P (x-(m+1))%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := f.stretch _ h
  have := h.1; have := h.2
  have v : Stump a c d m (cut a c P x) := by
    refine ⟨(crownMove g f.toCrown (by omega)).mpr (by omega),fun q=>f.gone q.1,?_,?_⟩
    · have := Rdrop g p h; have := f.even g; omega
    intro y t; have := f.roof y t.1; have := t.2; unfold D at this; omega
  rw [goodAt,and_iff_right p,stumpLoss g v,depth]
  have e : pop (cut a c P x) (a+m+1) (a+d+1)=pop P (a+m+1) (a+m+1+(x-(m+1))) := by
    apply Gap.intervalPop P _ (by omega) (by omega)
    intro y l u; exact and_congr_right fun _=>by unfold D; omega
  rw [e]

theorem Shore.xMove (g : FieldG a c r d m s) (f : Shore a c d m P) (h : i<m) :
    goodAt a c (clue a m) P i ↔ 2≤i ∧ i%2=0 ∧ pop P (2*a-m+i) (2*a)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v : spanT a m i P=pop P (2*a-m+i) (2*a) := by
    unfold spanT; rw [Gap.add _ (j:=2*a) (by omega) (by omega),pop0 (l:=2*a)
      (by intro y l u p; have := f.roof y p; omega),Nat.add_zero]
  rw [xMoves g f.toCrown h,choiceX,v,or_iff_right (fun w=>f.gone w.1),
    and_iff_right f.gone,and_iff_left (f.even g),and_assoc]

end
end EvenH
