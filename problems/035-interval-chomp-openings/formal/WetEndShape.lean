import WetEndEven
import CrestPassRail
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Row (a c k m i v : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  pos : 2≤i
  lo : i≤v
  hi : v≤m-4
  e : i%2=0
  ev : v%2=0
  left : ∀ z,z<i → P (3*a+z)
  pivot : P (3*a+v)
  align : ∀ z,2≤z → z<v → z%2=0 → P (3*a+(z+1)) → P (3*a+z)
  mid : ∃ t,∀ z,m-2≤z → z≤k → z≠t → P (3*a+z)
  h2 : P (3*a+(k+(m-2)))
  hn : ¬P (3*a+(k+(m-1)))
  hm : ¬P (3*a+(k+m))
  a0 : P (4*a)
  debt : hs a P%2=1
  cap : ∀ z,P z → z<4*a+k+2
  head : ∀ z,1≤z → z<i → P (4*a+z)
  top : ∀ z,P z → 4*a+i≤z → 4*a+i<z ∧ i=v ∧ ∀ j,j≤k+1 → P (3*a+j)
  odd : pop P (4*a+1) (4*a+k+2)%2=1

variable (s : Bounds a c k m) (p : Row a c k m i v P)
include s p

theorem Row.safe : P (3*a+(k-1)) ∨ P (3*a+(k-2)) := by
  have :=s.l;have :=s.w
  obtain ⟨t,h⟩:=p.mid
  by_cases e : k-1=t
  · exact .inr (h _ (by omega) (by omega) (by omega))
  exact .inl (h _ (by omega) (by omega) e)

theorem Row.spare (z : Nat) : ∀ y,∃ j,m<j ∧ j≤k ∧ 3*a+j≠y ∧ 3*a+j≠z ∧ P (3*a+j) := by
  have :=s.l;have :=s.w
  obtain ⟨t,h⟩:=p.mid
  intro y
  obtain ⟨j,l,u,b,r,n⟩ : ∃ j,m<j ∧ j≤k ∧ 3*a+j≠y ∧ 3*a+j≠z ∧ j≠t := by
    by_cases v₁:3*a+k≠y ∧ 3*a+k≠z ∧ k≠t
    · exact ⟨k,by omega,by omega,v₁⟩
    by_cases v₂:3*a+(k-1)≠y ∧ 3*a+(k-1)≠z ∧ k-1≠t
    · exact ⟨k-1,by omega,by omega,v₂⟩
    by_cases v₃:3*a+(k-2)≠y ∧ 3*a+(k-2)≠z ∧ k-2≠t
    · exact ⟨k-2,by omega,by omega,v₃⟩
    exact ⟨k-3,by omega,by omega,by omega⟩
  exact ⟨j,l,u,b,r,h _ (by omega) u n⟩

theorem Row.upper (l:4*a<x) (w:P x) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.pos;have :=p.cap x w
  let R:=duo a c P x (4*a)
  have q (z) (u:z<a) (h:P (3*a+z)) : R (3*a+z) :=
    ⟨⟨h,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨w,⟨p.a0,by unfold D;omega⟩,Even.loss (P:=R) s ⟨CrestPass.kept s.toSize p.f
    (by omega) (by omega),q 0 (by omega) (p.left _ (by omega)),q 1 (by omega) (p.left _ (by omega)),
    fun z y=>p.cap _ y.1.1,?_,?_,.inr ⟨fun u=>u.2 (.inl rfl),fun u=>p.hm u.1.1⟩,?_,?_⟩⟩
  · have r:=toggle (by omega) (Nat.le_refl (4*a)) (show cut a c P x (4*a) from
      ⟨p.a0,by unfold D;omega⟩) c
    change hs a (cut a c P x)+1=hs a R at r
    rw [extra l] at r
    change hs a R%2=0
    have :=p.debt;omega
  · have r:=popDrop (P:=P) (Q:=R) (show 4*a+1≤x from l) (p.cap x w) w (by
      intro z v d;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=p.odd;omega
  · intro y
    obtain ⟨j,l,u,m,_,z⟩:=p.spare s 0 y
    exact ⟨j,l,u,m,q _ (by omega) z⟩
  exact (p.safe s).imp (q _ (by omega)) (fun u=>.inl (q _ (by omega) u))

theorem Row.cross (l:2≤x) (u:x≤a) (w:P (3*a+x))
    (odd:pop P (4*a+1) (4*a+min x (k+2))%2=1) : Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.pos;have :=p.lo;have :=p.hi
  let R:=duo a c P (3*a+x) (4*a+1)
  have q (z) (u:z≤a) (ne:z≠x) (f:P (3*a+z)) : R (3*a+z) :=
    ⟨⟨f,by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (y:R z) (e:4*a<z): 4*a+2≤z ∧ z<4*a+min x (k+2) := by
    have :=p.cap z y.1.1;have d:=y.1.2;have r:=y.2;unfold D at d r;omega
  refine ⟨w,⟨p.head _ (by omega) (by omega),by unfold D;omega⟩,Even.loss (P:=R) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
     q 0 (by omega) (by omega) (p.left _ (by omega)),q 1 (by omega) (by omega) (p.left _ (by omega)),
     fun z y=>p.cap _ y.1.1,?_,?_,.inl (fun z=>z.2 (.inl rfl)),?_,?_⟩⟩
  · have h:=toggle (a:=a) (by omega) (by omega) w c
    change hs a P+1=hs a (cut a c P (3*a+x)) at h
    change hs a R%2=0
    unfold R duo;rw [Screen.DuoPass.FifthHigh.extra (a:=a) (by omega),←h]
    have :=p.debt;omega
  · rw [Rim.popAdd _ (j:=4*a+min x (k+2)) (by omega) (by omega),
      pop0 (l:=4*a+min x (k+2)) (by intro z l _ y;have :=cap z y (by omega);omega),Nat.add_zero,
      Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      pop0 (by intro z l u y;have :=cap z y (by omega);omega),Nat.zero_add,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popfull (l:=4*a+1) (by intro z l u;rw [show z=4*a+1 by omega];exact p.head _ (by omega) (by omega))] at odd
    omega
  · intro y
    obtain ⟨j,l,u,m,r,z⟩:=p.spare s (3*a+x) y
    exact ⟨j,l,u,m,q _ (by omega) (by omega) z⟩
  by_cases b:∃ z,4*a+m<z ∧ R z
  · obtain ⟨z,t,d⟩:=b
    have all:=(p.top _ d.1.1 (by omega)).2.2
    by_cases e:x=k-1
    · exact .inr (.inl (q _ (by omega) (by omega) (all _ (by omega))))
    exact .inl (q _ (by omega) (by omega) (all _ (by omega)))
  exact .inr (.inr (fun _ p=>Nat.le_of_not_gt fun x=>b ⟨_,x,p⟩))

#print axioms Row.cross
#print axioms Row.upper
end
end Screen.Coast.Wet
