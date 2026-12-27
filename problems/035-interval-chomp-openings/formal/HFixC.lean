import HWindow
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem fixedBy (g : FieldG a c r d m s) (f : Ready a c d P)
    (p : C a P j) (l : m≤x) (h : x<d) (u : x-m≤j) (v : j<x)
    (b : bs a P 0 x%2=0) (e : cs a P (x-m) x%2=1) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y : bs a (cut a c P (2*a+j)) 0 x=bs a P 0 x :=
    popEq (fun y _ z=>skipC (by omega) (by omega))
  have z : cs a (cut a c P (2*a+j)) (x-m) x+1=cs a P (x-m) x := by
    apply popDrop u v p
    intro y _ k; exact and_congr_right fun _=>by unfold D; omega
  refine ⟨x,by omega,(late g.toFrame (f.cutAt (by omega)) (by omega) h).mpr ⟨by omega,?_⟩⟩
  rw [show x+1-c=x-m by omega]; omega

theorem fixAt0 (g : FieldG a c r d m s) (f : Ready a c d P)
    (b : ∀ j, j<m → T a P j) (t : ∀ j, r≤j → j<a → T a P j)
    (p : C a P 1) :
    Hwin a c (cut a c P (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨2,by omega,attackTwo g.toFrame (by omega) g.width4 (f.cutAt (by omega))
    (fun j h=>(skipC (by omega) (by omega)).mpr (b _ (by omega)))
    (fun j l h=>(skipC (by omega) h).mpr (t _ (by omega) h))
    (fun u=>u.2 (.inl rfl)) ⟨p,by unfold D; omega⟩⟩

theorem fixWhole (g : FieldG a c r d m s) (f : Ready a c d P)
    (b : ∀ j, j<k → T a P j) (u : ∀ j, j<k → C a P j)
    (l : m+1≤k) (h : k≤s) (e : k%2=0) (z : 1≤j) (w : j<k) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let x := max (m+1) (j+1+(j+1)%2)
  have p : x≤k ∧ j<x ∧ x-m≤j ∧ x%2=0 ∧ m≤x := by
    unfold x; omega
  refine fixedBy g f (u j w) (x:=x) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · unfold bs; rw [popfull (fun y _ v=> b y (by omega))]; omega
  unfold cs; rw [popfull (fun y _ v=> u y (by omega))]; omega

theorem AllB.protect (g : FieldG a c r d m s) (f : AllB a c d s P)
    (w : j<s) : Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases z : j=0
  · subst j; exact fixAt0 g f.front (fun j h=> f.full j (by omega))
      (fun j _ h=>f.full j h) (f.strip _ (by omega))
  exact fixWhole g f.front (fun j h=>f.full j (by omega)) f.strip
    (by omega) (by omega) (by omega) (by omega) w

end
end EvenH
