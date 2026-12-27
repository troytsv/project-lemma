import FanFifthLast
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

theorem Bank.cross (s : Bounds a c k m) (p : Bank a c k m i j P) (x:Nat) (l:3*a<x) (v:x<4*a)
    (h:P x) (w:cut a c P x (4*a+k+u)) (t:i<u) (hi:u<m)
    (z:x≠3*a+(k+m-1)) : ¬goodAt a c off P x := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=s.e;have d:=w.2;unfold D at d
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  have h₀:=(p.q b (by omega)).mp h
  by_cases e:i=m-3
  · exact (p.far s e (by omega) (by omega) h).reject
  have key : i=4:=by omega
  by_cases a₁:b<5
  · exact (p.btm s key (by omega) (by omega) h).reject
  by_cases a₂:b≤m-2
  · by_cases c:b%2=0
    · exact (p.matching (x:=b) (y:=b) s key ⟨b,by omega⟩).reject
    exact (p.matching (x:=b) (y:=b+1) s key ⟨b+1,by omega⟩).reject
  obtain ⟨g,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤b)
  by_cases c:g%2=0
  · exact ((p.matching (x:=g) (y:=g) s key ⟨g,by omega⟩).flip (by unfold D;omega)).reject
  exact ((p.matching (x:=g+1) (y:=g) s key ⟨g+1,by omega⟩).flip (by unfold D;omega)).reject

theorem Bank.next (s : Bounds a c k m) (p : Bank a c k m i j P) (v:P x) (l:4*a<x) :
    ∃ y, cut a c P x y ∧ Bank a c k m i j (Interval.duo a c P x y) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  obtain ⟨a₁,a₂⟩:=(p.t x v).resolve_left (by omega)
  obtain ⟨y,b₁,b₂,t,ne⟩:=popOther a₁ a₂ v p.e
  have h:cut a c P x y:=⟨t,by unfold D;omega⟩
  refine ⟨y,h,⟨p.keys,p.l,p.u,kept s.toSize p.f (by omega) (by omega),?_,fun _ w=>p.t _ w.1.1,?_⟩⟩
  · intro z b;unfold Interval.duo cut D;rw [p.q z b]
    by_cases e:P (4*a) <;> simp [e] <;> omega
  have :=removeTwo v h a₁ a₂ b₁ b₂ (by omega);have :=p.e;omega

theorem Bank.low (s : Bounds a c k m) (p : Bank a c k m i j P) (l:x≤3*a)
    (w:cut a c P x (4*a+k+u)) (t:i<u) (hi:u<m) : ¬goodAt a c off P x := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  by_cases a₁:x=3*a
  · subst x
    have f:Room a c (3*a+1) P:=by
      refine ⟨p.f.toReady,?_⟩
      intro z b h;by_cases z₁:z<3*a
      · exact p.f.haveAt _ b z₁
      rw [show z=3*a by omega];exact p.q0 s
    exact (CoastPass.zero s.toSize s.e f (by omega)).reject
  have :=w.2;unfold D at this
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a+k≤x)
  rw [Nat.add_assoc];apply p.north s (by omega) _ (by omega)
  intro g
  obtain ⟨y,b,d,v,ne⟩:=popOther (by omega) (by omega) w.1 p.e
  have endY : P (4*a+k+(m-1)) := by
    rcases (by omega : 4*a+k+u=4*a+k+(m-1) ∨ y=4*a+k+(m-1)) with d|d
    · rw [←d];exact w.1
    rwa [←d]
  have a₀:=GapPass.covered s p.f endY (x:=k+m-1) (by omega) (by omega)
  exact (((p.q _ (by omega)).mp a₀).2.2.2.resolve_left (by omega)).2

end
end Screen.DuoPass.FanFifth
