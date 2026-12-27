import GCProtect
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Hole.protect (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : j<min i d) (v : 1≤j ∨ d=2*m) (p : C a P j) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  by_cases y : j=0
  · subst j
    exact edgeGuard g (by omega) (f.view g) (fun _ z=>f.stock _ (by omega) (by omega))
  by_cases last : j+1=i
  · refine protectCell g f.front p (x:=i+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (by omega)]; omega
    rw [f.sizeC g (by omega) (by omega) (by omega)]; omega
  let b := min (i-i%2) d
  have bound : m+1≤b ∧ b≤d ∧ b≤i ∧ b%2=0 ∧ j<b := by unfold b; omega
  refine coverPoint (k:=b) g f.front (fun _ l=>(f.atB _ (by omega)).mpr (by omega))
    (fun _ z l=>f.stock _ (by omega) (.inl z)) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end
end EvenG
