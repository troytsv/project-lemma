import FanFifthIsland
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

structure Levee (a c k m d : Nat) (P : Board) : Prop where
  f : Ready a c P
  cap : ∀ y, P y → y≤4*a
  diag : ∀ j, j<k+m → P (2*a+j)
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  up : ∀ j, m-2≤j → j≤m → P (3*a+j)
  h : ∀ j, 1≤j → j≤m-2 → P (3*a+(k+j))
  hm : ¬P (3*a+(k+m))
  few : pop (CrestPass.hole a P) (m+1) (k+1)=d
  l : d≤1

def face (a k m r : Nat) (P : Board) :=
  openAt ⟨true,true,false,ink P (2*a+(k+m))⟩
    ⟨true,true,ink P (3*a+(k+(m-1))),true⟩ solid r

theorem Levee.here (s : Bounds a c k m) (w : Levee a c k m i P) (l:1≤j) (h:j≤m-2) :
    joint a k P j=if ink P (3*a+j) then solid else behindH := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold joint;rw [Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
    onB.mpr (w.diag j (by omega)),onB.mpr (w.diag (k+j) (by omega)),onB.mpr (w.h j l h)]
  cases ink P (3*a+j) <;> rfl

theorem Levee.scan (s : Bounds a c k m) (w : Levee a c k m i P)
    (read : ∀ n r, 3+2*n+3=m → (r,i)∈rim →
      CrestRead.inside (joint a k P) ⟨true,true,ink P (4*a)⟩ n (face a k m r P)=1) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  obtain ⟨r,eqr⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  have z : (outside m (Profile.slot a P) r 3,i) ∈ rim := by
    rw [←w.few,←eqr,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by have :=w.few;have :=w.l;rw [eqr];omega)
    intro j l u
    unfold Profile.slot;rw [onB.mpr (w.diag _ (by omega))]
    cases ink P (3*a+j) <;> decide
  rw [←lowerBoard s.toSize (CrestWord.certify eqr len) w.f w.cap,CrestRead.calculate,Profile.tip,
    onB.mpr (show P (2*a) from w.diag 0 (by omega)),onB.mpr w.q0]
  suffices hh : ∀ r, header b (joint a k P) r=face a k m r P by
    rw [hh];exact read _ _ len z
  intro r;rw [header,len,show 3+2*b+2=m-1 by omega,show 3+2*b+1=m-2 by omega,
    w.here s (j:=m-2) (by omega) (by omega),onB.mpr (w.up _ (by omega) (by omega))]
  simp only [joint,face,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,
    onB.mpr (w.diag m (by omega)),onB.mpr (w.diag (m-1) (by omega)),onB.mpr (w.diag (k+(m-1)) (by omega)),
    onB.mpr (w.up m (by omega) (by omega)),onB.mpr (w.up (m-1) (by omega) (by omega)),offB.mpr w.hm,ite_true]

theorem Levee.use (s : Bounds a c k m) (w : Levee a c k m i P) (t : Clock)
    (ok:t.valid=true) (body:t.body=[solid,behindH]) (top:t.top=ink P (4*a))
    (foot: ((if ink P (3*a+2) then solid else behindH),behindH)∈t.foot)
    (head: ∀ r, (r,i)∈rim →
      (face a k m r P,pop P (3*a+2) (3*a+(m-3)+1)%2,0) ∈ t.states) : Loss a c off P := by
  have :=s.l;have :=s.e
  refine w.scan s ?_
  intro n r l z;rw [←top]
  apply Clock.read (P:=P) (a:=a) (k:=k) ok n m _ (by omega)
  · intro j b h;rw [w.here s (by omega) (by omega),body];split <;> simp
  · intro j b h;rw [w.here s (by omega) (by omega),ite_eq_right (by omega : j≠m)];split <;> rfl
  · rw [w.here s (j:=2) (by omega) (by omega),w.here s (j:=1) (by omega) (by omega),offB.mpr w.q1]
    exact foot
  have full : pop P (3*a+k+2) (3*a+k+(m-3)+1)=m-4 := by
    rw [popfull];omega
    intro x l h
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤x)
    rw [Nat.add_assoc];exact w.h _ (by omega) (by omega)
  rw [meter,show 3+2*n=m-3 by omega,full,ite_eq_right (by omega : ¬m≤m-3),
    show (pop P (3*a+2) (3*a+(m-3)+1)+(m-4))%2=pop P (3*a+2) (3*a+(m-3)+1)%2 by omega]
  exact head _ z

end
end Screen.DuoPass.FanFifth
