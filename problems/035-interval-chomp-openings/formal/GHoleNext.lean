import GHole
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Hole.noA (g : F a c r d m s) (f : Hole a c r d m i P) :
    ¬baseWin a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  rintro ⟨x,l,p⟩
  rcases (chooseA g (f.view g) l).mp p with ⟨_,k,_⟩|⟨_,b,k⟩|⟨h,u,k,t⟩
  · rw [f.toPost.count (by omega),ite_eq_left (by omega)] at k; omega
  · rw [f.sizeC g (.inr b) (by omega) (by omega)] at k; omega
  rw [f.toPost.count (by omega)] at k
  split at k
  · rw [f.sizeC g (by omega) (by omega) (by omega)] at t; omega
  rw [f.sizeC g (by omega) (by omega) (by omega)] at t; omega

theorem Hole.lowHit (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : j<m-1) (z : T a P j) :
    baseWin a c d m (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  let x := if d<i then d+1 else d
  have b : m≤x ∧ x≤d+1 ∧ j<x ∧ j≤x-m := by unfold x; split <;> omega
  refine ⟨x,by omega,(late g (f.front.cutAt (by omega)) (by omega) b.2.1).mpr ⟨?_,?_⟩⟩
  · have k := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _) b.2.2.1 z
      (fun y _ u=>topMove (by omega) (by omega))
    have w := f.toPost.count (x:=x) (by omega)
    unfold bs at *; by_cases o : d<i
    · have y : x=d+1 := ite_eq_left o
      rw [ite_eq_right (by omega)] at w; omega
    have y : x=d := ite_eq_right o
    rw [ite_eq_left (by omega)] at w; omega
  unfold cs
  rw [pop0 (by intro t k w p; have := p.2; unfold D at this; omega)]

theorem Hole.next (g : F a c r d m s) (f : Hole a c r d m i P) (h : j<a) (p : T a P j) :
    baseWin a c d m (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  have ne := (f.atB _ h).mp p
  by_cases y : r≤j
  · refine ⟨0,by omega,(zero g (f.front.cutAt (by omega))).mpr ?_⟩
    have z := popDrop (Q:=T a (cut a c P (a+j))) y h p
      (fun t _ b=>topMove h b)
    rw [popfull (P:=T a P) (fun z l v=>f.toPost.top f.up l v)] at z
    unfold bs; omega
  by_cases u : j<m-1
  · exact f.lowHit g u p
  refine ⟨a-2,by omega,(middleEnd g (f.front.cutAt (by omega))
    (fun _ l=>(topMove h (by omega)).mpr ⟨(f.view g).west _ l,by omega⟩)
    (fun _ k z=>(topMove h (by omega)).mpr ⟨(f.view g).east _ k (by omega),by omega⟩)).mpr ⟨?_,?_⟩⟩
  · have z := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _) (show j<a-2 by omega) p
      (fun t _ b=>topMove h (by omega))
    have q := f.toPost.count (x:=a-2) (by omega)
    rw [ite_eq_left (by omega)] at q
    unfold bs at *; omega
  unfold cs
  rw [pop0 (by
    intro z b v t
    have := f.toPost.bound (j:=z) (by omega) t.1
    have := t.2; unfold D at this; omega)]

end
end EvenG
