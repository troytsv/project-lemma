import HWindows
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem failSmallB (g : FieldG a c r d m s) (k : AllB a c d s P) (h : i+m<d) :
    Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨s+1,by omega,(late g.toFrame (k.front.cutAt (by omega)) (by omega)
    (by omega)).mpr ⟨?_,?_⟩⟩
  · have b := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) (Nat.zero_le _)
      (show i<s+1 by omega) (k.full i (by omega)) (fun z _ u=>topMove (by omega) (by omega))
    rw [popfull (P:=T a P) (fun z _ u=>k.full z (by omega))] at b; unfold bs; omega
  unfold cs
  rw [pop0 (by intro j l u p; have := p.2; unfold D at this; omega)]

theorem failEvenB (g : FieldG a c r d m s) (k : AllB a c d s P)
    (l : d≤m+i) (h : i≤s) (v : i%2=0) : Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := post g k (i:=i) (by omega) (by omega)
  refine ⟨i+1,by omega,(late g.toFrame p.front (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [p.count (by omega),ite_eq_left (show i<i+1 by omega)]; omega
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=i+1+1-c) (d:=i) (by omega) (by omega) ?_,
    popfull (by intros; trivial)]
  · omega
  intro j w u
  rw [true_and]
  exact ⟨fun t=>⟨w,p.bound (by omega) t⟩,fun t=>⟨k.strip j (by omega),by unfold D; omega⟩⟩

def windowRule (a r d m s : Nat) (P : Board) (i : Nat) :=
  d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
  (cs a P (min i s) i + ds a P (i-m) (min i s))%2=0 ∧
  ds a P (max (i-m) (min i s)) i%2=0

theorem listB (g : FieldG a c r d m s) (k : AllB a c d s P) (h : i<a) :
    goodAt a c (triple a) P (a+i) ↔ windowRule a r d m s P i := by
  by_cases w : d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i)
  · rw [testWindow g k w.1 w.2.1 w.2.2,windowRule,and_iff_right w.1,
      and_iff_right w.2.1,and_iff_right w.2.2]
  refine iff_of_false (fun v=>?_ ) (fun q=>w ⟨q.1,q.2.1,q.2.2.1⟩)
  by_cases l : r≤i
  · exact (fixB g k.front (fun j _ u=>k.full j u) h (.inr l)).blocks v.2
  by_cases u : i+m<d
  · exact (failSmallB g k u).blocks v.2
  exact (failEvenB g k (i:=i) (by omega) (by omega) (by omega)).blocks v.2

#print axioms AllB.zero
#print axioms listB

end
end EvenH
