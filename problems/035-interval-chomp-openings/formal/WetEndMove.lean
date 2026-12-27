import WetEndShape
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (p : Row a c k m i v P)
include s p

theorem Row.step (l:2≤x) (u:x≤k+1)
    (d:2≤z) (b:z≤i) (e:z%2=0) (pr:P (3*a+x))
    (cases : (z=y ∧ x=y+1 ∧ x<i) ∨
      (z=i ∧ i=v ∧ y=i+1 ∧ y<x ∧ ∀ j,j≤k+1 → P (3*a+j))) :
    ∃ t,cut a c P (3*a+x) t ∧ Row a c k m z v (duo a c P (3*a+x) t) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.pos;have :=p.lo;have :=p.hi
  have bounds : 2≤y ∧ y<x ∧ z≤y ∧ y≤z+1 ∧ y<m-2 ∧ x≠v ∧ y≠v := by
    rcases cases with g|g <;> omega
  have y₀:P (3*a+y) := by
    rcases cases with g|⟨_,_,_,_,h⟩
    · exact p.left _ (by omega)
    exact h _ (by omega)
  let R:=duo a c P (3*a+x) (3*a+y)
  have eq (j) (w:j≤a) (h:P (3*a+j)) (l:j≠x) (d:j≠y) : R (3*a+j) :=
    ⟨⟨h,by unfold D;omega⟩,by unfold D;omega⟩
  have cap (j) (w:R j) : j<4*a+z := by
    have :=p.cap _ w.1.1;have y:=w.2;unfold D at y
    rcases cases with g|g
    · omega
    apply Nat.lt_of_not_ge;intro r
    have :=p.top _ w.1.1 (by omega)
    omega
  have head (j) (l:1≤j) (u:j<z) : R (4*a+j) :=
    ⟨⟨p.head _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨3*a+y,⟨y₀,by unfold D;omega⟩,CrestPass.kept s.toSize p.f (by omega) (by omega),
    d,by omega,p.hi,e,p.ev,fun _ j=>eq _ (by omega) (p.left _ (by omega)) (by omega) (by omega),
    eq _ (by omega) p.pivot (by omega) (by omega),?_,?_,
    eq _ (by omega) p.h2 (by omega) (by omega),fun q=>p.hn q.1.1,fun q=>p.hm q.1.1,
    ⟨⟨p.a0,by unfold D;omega⟩,by unfold D;omega⟩,?_,
    fun j w=>by have :=cap _ w;omega,head,fun j w h=>by have :=cap _ w;omega,?_⟩
  · intro j l h o w
    have w₁:=w.1.2;have w₂:=w.2;unfold D at w₁ w₂
    apply eq _ (by omega) (p.align _ l h o w.1.1)
    · rcases cases with g|g <;> omega
    rcases cases with g|g <;> omega
  · rcases cases with g|⟨_,_,_,_,all⟩
    · obtain ⟨t,r⟩:=p.mid
      exact ⟨t,fun _ l u b=>eq _ (by omega) (r _ l u b) (by omega) (by omega)⟩
    exact ⟨x,fun _ l u b=>eq _ (by omega) (all _ (by omega)) b (by omega)⟩
  · have h₁:=toggle (a:=a) (by omega) (by omega) pr c
    have h₂:=toggle (a:=a) (by omega) (by omega)
      (show cut a c P (3*a+x) (3*a+y) from ⟨y₀,by unfold D;omega⟩) c
    have :=p.debt;unfold hs at this ⊢;unfold duo;omega
  change pop R _ _%2=1
  rw [Rim.popAdd _ (j:=4*a+z) (by omega) (by omega),
    pop0 (l:=4*a+z) (by intro j l u w;have :=cap j w;omega),
    popfull (by intro j l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤j)
                exact head j (by omega) (by omega))]
  omega

theorem Row.next (l:2≤x) (w:P (3*a+x))
    (o:pop P (4*a+1) (4*a+min x (k+2))%2≠1) :
    ∃ z t,cut a c P (3*a+x) t ∧ Row a c k m z v (duo a c P (3*a+x) t) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.pos;have :=p.lo;have :=p.hi;have :=p.e
  have u : x≤k+1 := by
    apply Nat.le_of_not_gt;intro d
    rw [Nat.min_eq_right (by omega)] at o
    exact o p.odd
  rw [Nat.min_eq_left (by omega)] at o
  have full (z) (h:z≤i) : pop P (4*a+1) (4*a+z)=4*a+z-(4*a+1) := by
    apply popfull
    intro j l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤j)
    exact p.head j (by omega) (by omega)
  by_cases v:x≤i
  · rw [full x v] at o
    exact ⟨x-1,p.step s (y:=x-1) l u (by omega) (by omega) (by omega) w (.inl (by omega))⟩
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),full i (by omega)] at o
  obtain ⟨z,a₀,b,zp⟩:=popPoint (by omega:pop P (4*a+i) (4*a+x)≠0)
  obtain ⟨r,t,m⟩:=p.top _ zp a₀
  exact ⟨i,p.step s (y:=i+1) l u p.pos (by omega) p.e w (.inr ⟨rfl,t,rfl,by omega,m⟩)⟩

#print axioms Row.next
end
end Screen.Coast.Wet
