import GXMove
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def allowed (a m : Nat) (P : Board) (i : Nat) :=
  2≤i ∧ i<m-2 ∧ i%2=0 ∧ pop P (2*a-m+i) (2*a+i)%2=0

theorem crestAll (g : F a c r d m s) (e : d≠2*m)
    (f : Front a c (coast a d m) (a+(m-2)) P) : Crest a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨e,⟨f.1,fun _ h=>f.2.1 _ (by omega),f.2.2⟩,fun j l=>f.2.1 _ (by omega) (.inl l),
    fun j l h=>f.2.1 _ h (.inr ⟨by omega,.inl e⟩)⟩

theorem crestList (g : F a c r d m s) (e : d≠2*m)
    (f : Front a c (coast a d m) (a+(m-2)) P) (h : i<a+(m-2)) :
    goodAt a c (wake a d m) P i ↔ allowed a m P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have b := crestAll g e f
  have full (x) (l : 2*m-2≤x) (u : x<r+1) : P x := f.2.1 _ (by omega) (.inr ⟨l,.inl e⟩)
  by_cases w : i<m-2
  · rw [b.move g w,popfull full,allowed]
    split <;> omega
  refine iff_of_false (fun v=>?_) (fun v=>w v.2.1)
  have z := f.1 _ v.1; unfold coast at z
  by_cases p : r+1≤i
  · exact (recursion.mp v.2).1 (b.lock g p h)
  exact (recursion.mp v.2).2 ⟨_,b.midHit g full (by omega) (by omega)⟩

abbrev origin (a c d : Nat) := 8*a-2*c+(2*a+d)

theorem listX (g : F a c r d m s) (e : d≠2*m)
    (f : Front a c (Physical.Board a c) (origin a c d+(a+(m-2))) P)
    (h : x<origin a c d+(a+(m-2))) :
    goodAt a c off P x ↔ ∃ i, x=origin a c d+i ∧ 2≤i ∧ i<m-2 ∧ i%2=0 ∧
      pop P (origin a c d+(2*a-m+i)) (origin a c d+(2*a+i))%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have high (j) (u : a≤j) : coast a d m j := .inr ⟨by omega,.inl e⟩
  have q := slideFront (coast a d m) f (fun j _=>fullAfter g.grid.region
    (b:=origin a c d) (by unfold origin; omega) j)
  rw [((fromD g).gate high).moves (f.freeze high (by omega)) ((crestAll g e q).silent g)]
  apply exists_congr; intro i
  apply and_congr_right; intro y
  rw [crestList g e q (by unfold origin at *; omega),allowed,offsetPop]
  have p : pop (slide (origin a c d) (coast a d m) P) (2*a-m+i) (2*a+i)=
      pop (fun j=>P (origin a c d+j)) (2*a-m+i) (2*a+i) :=
    popEq (fun _ l _=>and_iff_right (high _ (by omega)))
  rw [p]
end
end EvenG
