import GStock
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem early (g : FieldG a c r d m s) (k : Stock a c d m P) (h : i+m<d+2) :
    baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨d+1,by omega,(late g (k.front.cutAt (by omega)) (by omega)
    (by omega)).mpr ⟨?_,?_⟩⟩
  · have b := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) (Nat.zero_le _)
      (show i<d+1 by omega) (k.full i (by omega)) (fun z _ u=>topMove (by omega) (by omega))
    rw [popfull (P:=T a P) (fun z _ u=>k.full z (by omega))] at b; unfold bs; omega
  unfold cs
  rw [pop0 (by intro j l u p; have := p.2; unfold D at this; omega)]

theorem earlyEven (g : FieldG a c r d m s) (k : Stock a c d m P)
    (l : d+2≤m+i) (h : i≤d) (v : i%2=0) : baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := k.post g (i:=i) (by omega) (by omega)
  refine ⟨i+1,by omega,(late g (P:=cut a c P (a+i)) p.front (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [p.count (by omega),ite_eq_left (show i<i+1 by omega)]; omega
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=i+1+1-c) (d:=i) (by omega) (by omega) ?_,
    popfull (by intros; trivial)]
  · omega
  intro j w u
  rw [true_and]
  exact ⟨fun t=>⟨w,p.bound (by omega) t⟩,fun t=>⟨k.stock j (by omega) (.inl (by omega)),by unfold D; omega⟩⟩


structure Hole (a c r d m i : Nat) (P : Board) extends Post a c (d+2) m i P where
  floor : d+2≤m+i
  up : i<r
  valid : i%2=1 ∨ d<i
  stock : ∀ j, j<min i d → (1≤j ∨ d=2*m) → C a P j

theorem Hole.view (g : F a c r d m s) (f : Hole a c r d m i P) : ReadyG a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor
  exact ⟨f.front,fun _ l=>(f.atB _ (by omega)).mpr (by omega),
    fun _=>f.toPost.top f.up⟩

theorem Hole.sizeC (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : 1≤b ∨ d=2*m) (u : v≤a) (w : v≤d ∨ i≤d) :
    cs a P b v=min v i-b := by
  have := g.eq; have := g.big; have := f.up
  unfold cs
  rw [Gap.intervalPop (fun _=>True) _ (b:=b) (d:=min v i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro j t h; rw [true_and]
  exact ⟨fun p=>by have := f.toPost.bound (by omega) p; omega,
    fun z=>f.stock _ (by omega) (by omega)⟩

end
end EvenG
