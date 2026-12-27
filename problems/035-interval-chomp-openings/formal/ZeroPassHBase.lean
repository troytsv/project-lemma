import ZeroPassHTip
import ZeroPassDesk
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

/-- The last missing H-index is even exactly when A₁ is absent. -/
structure Station (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  lo : 4≤i
  hi : i≤m
  gap : ¬P (3*a+(k+i))
  run : ∀ t,i<t → t≤m → P (3*a+(k+t))
  base : ∀ t,t≤k → P (3*a+t)
  tip : P (4*a+1) ↔ i%2=1
  cap : ∀ x,P x → 4*a≤x → x=4*a+1 ∨ 4*a+3≤x ∧ x≤4*a+k+3
  e : hs a P%2=i%2
  high : pop P (4*a+3) (5*a)%2=0

theorem Station.q0 (p : Station a c k m i P) : P (3*a) := p.base 0 (by omega)
theorem Station.q1 (s : Bounds a c k m) (p : Station a c k m i P) : P (3*a+1) := by
  have :=s.l;have :=s.w;exact p.base 1 (by omega)

theorem Station.later (s : Bounds a c k m) (p : Station a c k m i P)
    (g : P x) (u : 4*a+3≤x) :
    ∃ y,cut a c P x y ∧ Station a c k m i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l
  have :=p.cap _ g (by omega)
  obtain ⟨y,b,v,q,d⟩:=popOther u (by omega) g p.high
  obtain ⟨r,_,e⟩:=Narrow.upperPair (by omega) (by omega) (by omega) v g q d.symm c
  refine ⟨y,⟨q,by unfold D;omega⟩,holdDuo s p.f (by omega) (by omega),p.lo,p.hi,
    fun z=>p.gap z.1.1,fun t l w=>(r _ (by omega)).mpr (p.run t l w),
    fun t h=>(r _ (by omega)).mpr (p.base _ h),?_,fun _ b=>p.cap _ b.1.1,?_,?_⟩
  · rw [duo_eq,and_iff_left (by unfold Gone D;omega)];exact p.tip
  · unfold duo;rw [extra (by omega),extra (by omega)];exact p.e
  have :=e (4*a+3) (5*a) u (by omega) b v (by omega)
  have :=p.high;omega

theorem Station.after (s : Bounds a c k m) (p : Station a c k m i P)
    (l : 1≤t) (u : t<a) (d : t≠3) (g : P (3*a+t)) :
    let R := play2 a c t 3 P
    Room a c (3*a) R ∧ (∀ z,z<a → (R (3*a+z) ↔ P (3*a+z) ∧ z≠t ∧ z≠3)) ∧
    (∀ y, R y → 4*a≤y → y=4*a+1) ∧ hs a R%2=i%2 ∧
    (R (4*a+1) ↔ i%2=1 ∧ t≠1) := by
  have :=s.sum;have :=s.l;have :=s.offset;have :=s.w
  refine ⟨holdDuo s p.f (by omega) (by omega),?_,?_,?_,?_⟩
  · intro z b;unfold play2;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  · intro y b v; have :=p.cap y b.1.1 v;have :=b.2;unfold D at this;omega
  · unfold hs play2 duo
    have q : cut a c P (3*a+t) (3*a+3) := ⟨p.base _ (by omega),by unfold D;omega⟩
    rw [←Narrow.toggle (by omega) (by omega) q c,←Narrow.toggle (by omega) (by omega) g c]
    have e:=p.e;unfold hs at e;omega
  unfold play2;rw [duo_eq,p.tip];apply and_congr_right;intro _;unfold Gone D;omega

#print axioms Station.later
#print axioms Station.after

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
