import GHoleNext
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem protectCell (g : FieldG a c r d m s) (f : Full a c d P)
    (p : C a P j) (l : m≤x) (h : x≤d+1) (u : x-m≤j) (v : j<x)
    (b : bs a P 0 x%2=0) (e : cs a P (x-m) x%2=1) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y : bs a (cut a c P (2*a+j)) 0 x=bs a P 0 x :=
    popEq (fun y _ z=>skipC (by omega) (by omega))
  have z : cs a (cut a c P (2*a+j)) (x-m) x+1=cs a P (x-m) x := by
    apply popDrop u v p
    intro y _ k; exact and_congr_right fun _=>by unfold D; omega
  refine ⟨x,by omega,(late g (f.cutAt (by omega)) (by omega) h).mpr ⟨by omega,?_⟩⟩
  rw [show x+1-c=x-m by omega]; omega


theorem coverPoint (g : F a c r d m s) (f : Full a c d P)
    (b : ∀ j, j<k → T a P j) (u : ∀ j, 1≤j → j<k → C a P j)
    (l : m+1≤k) (h : k≤d) (e : k%2=0) (z : 1≤j) (w : j<k) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let x := max (m+1) (j+1+(j+1)%2)
  have p : x≤k ∧ j<x ∧ x-m≤j ∧ x%2=0 ∧ m+1≤x := by
    unfold x; omega
  refine protectCell g f (u j z w) (x:=x) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · unfold bs; rw [popfull (fun _ _ v=>b _ (by omega))]; omega
  unfold cs; rw [popfull (fun _ l v=>u _ (by omega) (by omega))]; omega

theorem edgeGuard (g : F a c r d m s) (e : d=2*m) (f : ReadyG a c r d m P)
    (u : ∀ j, j<m-1 → C a P j) :
    baseWin a c d m (cut a c P (2*a)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w : ReadyG a c r d m (cut a c P (2*a)) :=
    ⟨f.full.cutAt (by omega),fun _ l=>(skipC (by omega) (by omega)).mpr (f.west _ l),
     fun _ l k=>(skipC (by omega) k).mpr (f.east _ l k)⟩
  refine ⟨m-1,by omega,(w.edge g e).mpr ?_⟩
  have q : cs a (cut a c P (2*a)) 0 (m-1)+1=cs a P 0 (m-1) :=
    popDrop (x:=0) (by omega) (by omega) (u _ (by omega))
      (fun _ _ v=>and_congr_right fun _=>by unfold D; omega)
  unfold cs at *
  rw [popfull (P:=C a P) (fun _ _ h=>u _ h)] at q; omega

end
end EvenG
