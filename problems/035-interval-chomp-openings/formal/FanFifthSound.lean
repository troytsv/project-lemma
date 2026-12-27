import FanFifthEven
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

def silent (e : Bool) : Clock :=
  ⟨if e then [(171,0,0),(172,1,0),(174,1,0),(175,0,0),(205,0,0),(206,1,0),(211,1,0),
     (212,0,0),(214,0,0),(631,0,0),(653,1,0),(660,1,0),(727,1,0),(729,0,0),(790,0,0)]
   else [(130,1,0),(131,0,0),(142,1,0),(143,0,0),(145,0,0),(146,1,0),(203,0,0),
     (204,1,0),(488,1,0),(497,1,0),(516,0,0),(519,0,0)],
    glyphs,if e then [(solid,behindH),(behindH,behindH)] else [(solid,behindH)],false⟩
theorem silentOk (e : Bool) : (silent e).valid=true := by cases e <;> decide +kernel
theorem silentFirst (e:Bool) :
    (rim.all fun t=>glyphs.all fun g=>
      if t.2≤1 then decide ((openAt ⟨true,true,false,e⟩ first g t.1,
         (t.2+space e+weight g)%2,0)∈(silent e).states) else true)=true := by
  cases e <;> decide +kernel
structure Sound (a c k m : Nat) (P : Board) : Prop where
  f : Ready a c P
  d : ∀ z, z<k+m → P (2*a+z)
  tail : ∀ y, P y → y≤4*a ∨ 4*a+k+5≤y ∧ y≤4*a+k+(m-2)
  a0 : ¬P (4*a)
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  q2 : ¬P (2*a+(k+m)) → P (3*a+2)
  qh : ∀ j, m-1≤j → j≤m → P (3*a+j)
  h : ∀ j, 1≤j → j≤2 → P (3*a+(k+j))
  hm : ∀ j, m-1≤j → j≤m → ¬P (3*a+(k+j))

def faint (a k m:Nat) (P:Board) := space (ink P (2*a+(k+m)))

theorem Sound.read (s : Bounds a c k m) (p:Sound a c k m P) (cap:∀ z, P z → z≤4*a)
    (few : pop (CrestPass.hole a P) (m+1) (k+1)≤1)
    (d : meter a k P (m-2)%2=(pop (CrestPass.hole a P) (m+1) (k+1)+faint a k m P)%2) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  obtain ⟨r,eqr⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  have z : (outside m (Profile.slot a P) r 3,pop (CrestPass.hole a P) (m+1) (k+1)) ∈ rim := by
    rw [←eqr] at few
    rw [←eqr,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro j l u
    unfold Profile.slot;rw [onB.mpr (p.d _ (by omega))]
    cases ink P (3*a+j) <;> decide
  rw [←lowerBoard s.toSize (CrestWord.certify eqr len) p.f cap,CrestRead.calculate,Profile.tip,
    onB.mpr (show P (2*a) from p.d 0 (by omega)),onB.mpr p.q0,offB.mpr p.a0]
  let e:=ink P (2*a+(k+m))
  have row (j) (l:1≤j) (h:j<m) :
      joint a k P j=⟨ink P (3*a+j),true,ink P (3*a+(k+j)),true⟩ := by
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,
      onB.mpr (p.d _ (by omega)),onB.mpr (p.d _ (by omega))]
  have all (j) (l:1≤j) (h:j<m) : joint a k P j∈glyphs := by
    rw [row j l h]
    cases ink P (3*a+j) <;> cases ink P (3*a+(k+j)) <;> decide
  apply Clock.read (P:=P) (a:=a) (k:=k) (silentOk e) b m _ (by omega)
  · intro j l h;exact all _ (by omega) (by omega)
  · intro j l h;rw [row _ (by omega) (by omega),ite_eq_right (by omega:j≠m)];rfl
  · rw [row 2 (by omega) (by omega),row 1 (by omega) (by omega),offB.mpr p.q1,
      onB.mpr (p.h 1 (by omega) (by omega)),onB.mpr (p.h 2 (by omega) (by omega))]
    by_cases n:P (2*a+(k+m))
    · unfold e;rw [onB.mpr n];cases ink P (3*a+2) <;> decide
    unfold e;rw [offB.mpr n,onB.mpr (p.q2 n)];decide
  have m0 : joint a k P m=⟨true,true,false,e⟩ := by
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,
      onB.mpr (p.d m (by omega)),onB.mpr (p.qh m (by omega) (by omega)),
      offB.mpr (p.hm m (by omega) (by omega))]
  have m1 : joint a k P (m-1)=first := by
    rw [row _ (by omega) (by omega),onB.mpr (p.qh _ (by omega) (by omega)),
      offB.mpr (p.hm _ (by omega) (by omega))];rfl
  have y:=List.all_eq_true.mp (List.all_eq_true.mp (silentFirst e) _ z) _ (all (m-2) (by omega) (by omega))
  rw [ite_eq_left few,decide_eq_true_eq] at y
  rw [show m-2=3+2*b+1 by omega,tick _ _ _ (by omega)] at d
  unfold faint at d
  rw [header,len,show 3+2*b+2=m-1 by omega,show 3+2*b+1=m-2 by omega,m0,m1,
    ite_eq_right (by omega:¬m≤3+2*b),
    show meter a k P (3+2*b)%2=(pop (CrestPass.hole a P) (m+1) (k+1)+space e+
      weight (joint a k P (m-2)))%2 by unfold e;rw [show m-2=3+2*b+1 by omega];omega]
  exact y

end
end Screen.DuoPass.FanFifth
