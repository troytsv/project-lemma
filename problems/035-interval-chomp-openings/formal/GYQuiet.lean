import GYAlert
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem redundant (h : D a c y x) : cut a c (cut a c P x) y = cut a c P y := by
  funext z; apply propext
  exact ⟨fun u=>⟨u.1.1,u.2⟩,fun p=>⟨⟨p.1,fun e=>p.2 (D.trans h e)⟩,p.2⟩⟩

theorem hushAfter (g : F a c r d m s) (f : Stage a c r d P)
    (u : hush a c d m P) (b : a≤x)
    (ok : ∀ i, i≤m-1 → left a (cut a c P x) i%2=1 →
      (i=m-1 ∨ right a r (cut a c P x) i%2=1) → D a c i x) :
    hush a c d m (cut a c P x) := by
  intro i l w
  obtain ⟨h,j,v⟩ := (f.up g b).alert g l w
  exact u _ l ⟨w.1.1,by rw [← redundant (P:=P) (ok _ h j v)]; exact w.2⟩

theorem Stage.anchor (f : Stage a c r d P) (g : F a c r d m s)
    (h : 2*a≤x) (p : P x) (l : m-2≤i) (u : i≤m) :
    T a P i ∧ D a c (a+i) x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.roof _ h p
  have t : D a c (a+i) x := by unfold D; omega
  exact ⟨f.row.2.2 _ p _ (.inr (by omega)) t,t⟩

theorem leftSame (h : j<a) (k : m≤j+1) (t : m≤a) :
    left a (cut a c P (a+j)) (m-1) = left a P (m-1) := by
  apply popEq; intro z _ v
  rw [topMove h (by omega),and_iff_left (by omega)]

theorem Stage.noC (f : Stage a c r d P) (g : F a c r d m s)
    (h : m-2≤j) (u : j≤m) :
    cs a (cut a c P (a+j)) 0 a=0 := by
  apply pop0
  intro y l b v
  exact v.2 (f.anchor g (by omega) v.1 h u).2

theorem vanish (g : F a c r d m s) (f : Stage a c r d P)
    (u : hush a c d m P) (h : 2*a≤x) (p : P x) :
    hush a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.roof _ h p
  apply hushAfter g f u (by omega)
  intro i e _ _; unfold D; omega

end
end EvenG
