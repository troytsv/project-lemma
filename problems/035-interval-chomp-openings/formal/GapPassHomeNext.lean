import GapPassHomeStack
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur
variable (s:Bounds a c k n) (p:Stack a c k n i r P)
include s p

theorem Stack.upper (l:4*a+2≤x) (g:P x):
    ∃ y t,cut a c P x y ∧ Stack a c k n t r (duo a c P x y):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  have :=p.cap _ g
  obtain ⟨y,t,py,d,v,w,idx,nxt,openX⟩:
      ∃ y t,P y ∧ x≠y ∧ 4*a+2≤y ∧ y<5*a ∧ (2≤t ∧ t+2≤n ∧ t%2=0) ∧
        (t=i ∨ 4*a+t=x ∨ 4*a+t=y) ∧ (t≤i ∧ 4*a+t≤x ∧ 4*a+t≤y):=by
    by_cases pos:4*a+i≤x
    · have e:=p.e
      rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),
        popfull (fun z l r=>p.head z (by omega) r)] at e
      obtain ⟨y,u,w,h,d⟩:=popOther pos (by omega:x<5*a) g (by omega)
      exact ⟨y,i,h,d.symm,by omega,w,p.idx,.inl rfl,by omega⟩
    by_cases even:x%2=0
    · exact ⟨x+1,x-4*a,p.head _ (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨x-1,x-1-4*a,p.head _ (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨eq,top,count⟩:=Narrow.upperPair (by omega) (by omega) (by omega) w g py d c
  refine ⟨y,t,⟨py,by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),
    fun z u=>(eq _ (by omega)).mpr (p.base _ u),
    fun h=>p.absent h.1.1,idx,p.high,fun t=>p.drop t.1.1,
    fun z l u=>(eq _ (by omega)).mpr (p.run _ l u),fun z h=>p.cap _ h.1.1,?_,?_,?_,?_⟩
  · rw [top _ (by omega)]
    rintro ⟨h,m⟩;exact p.miss (by rwa [show i=t by omega])
  · intro z l r;rw [top _ (by omega)];exact ⟨p.head _ l (by omega),by omega⟩
  · unfold duo;rw [FifthHigh.extra (by omega),FifthHigh.extra (by omega)];exact p.h
  have :=count (4*a+2) (5*a) l (by omega) v w (by omega);have :=p.e;omega

theorem Stack.raise (l:r<t) (u:t<n) (e:t%2=0):
    cut a c P (3*a+(k+t)) (3*a+(k+(t+1))) ∧
      Stack a c k n i (t+1) (duo a c P (3*a+(k+t)) (3*a+(k+(t+1)))):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  have x:=p.run t l (by omega)
  have g:cut a c P (3*a+(k+t)) (3*a+(k+(t+1))):=⟨p.run _ (by omega) (by omega),by unfold D;omega⟩
  refine ⟨g,kept s.toSize p.f (by omega) (by omega),
    fun z u=>⟨⟨p.base z u,by unfold D;omega⟩,by unfold D;omega⟩,fun v=>p.absent v.1.1,p.idx,
    by omega,fun v=>v.2 (.inl rfl),fun z l u=>⟨⟨p.run _ (by omega) u,by unfold D;omega⟩,by unfold D;omega⟩,
    fun z v=>p.cap _ v.1.1,fun v=>p.miss v.1.1,
    fun z l u=>⟨⟨p.head z l u,by unfold D;omega⟩,by unfold D;omega⟩,
    twice (by omega) (by omega) x (by omega) (by omega) g p.h,?_⟩
  rw [popEq (Q:=P)]
  · exact p.e
  intro z l u
  refine ⟨fun v=>v.1.1,fun v=>?_⟩
  have :=p.cap _ v;exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩

#print axioms Stack.upper
#print axioms Stack.raise
end Shade
end
end Screen.DuoPass.Film
