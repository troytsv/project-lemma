import FanFifthPort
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

theorem Bank.a0 (s : Bounds a c k m) (p : Bank a c k m i j P) (a0:P (4*a)) :
    Answer a c P (4*a) (3*a+(m+1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  refine p.port s (.inr ⟨k+m+1,.inr (.inr (.inr rfl)),by omega⟩) ?_ a0
  rintro R w rfl
  refine w.high s ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (fun h=>h.1.2 (.inl rfl)) (p.even s (by
    intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩))
  exact ⟨⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨by omega,a0⟩⟩,
    by unfold D;omega⟩,by unfold D;omega⟩

theorem Bank.btm (s : Bounds a c k m) (p : Bank a c k m i j P) (key:i=4) (v:2≤x) (d:x≤3)
    (h:P (3*a+x)) : Answer a c P (3*a+x) (3*a+(m+1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=(p.q _ (by omega)).mp h
  refine p.port s (.inr ⟨x,by unfold FanFifth.port;omega,rfl⟩) ?_ h
  rintro R w rfl
  refine w.small s ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
  · unfold Interval.duo cut D;rw [p.q _ (by omega)];by_cases z:P (4*a) <;> simp [z] <;> omega
  intro z l u;unfold Interval.duo cut D;rw [p.q _ (by omega)];omega

theorem Bank.second (s : Bounds a c k m) (p : Bank a c k m i j P) (b:j=2) (a0:P (4*a)) :
    Answer a c P (3*a+(k+m-1)) (3*a+(m+1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  refine p.port s (.inr ⟨k+m-1,.inr (.inr (.inl rfl)),rfl⟩) ?_
    ((p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨rfl,a0⟩⟩)
  rintro R w rfl
  refine w.two s ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (fun v=>v.1.2 (by unfold D;omega)) ⟨⟨a0,by unfold D;omega⟩,by unfold D;omega⟩
    (fun v=>by have :=(p.q _ (by omega)).mp v.1.1;omega) (i:=i) (by omega) (by omega) ?_
  intro z l u;unfold Interval.duo cut D;rw [p.q _ (by omega)];omega

theorem Bank.nm (s : Bounds a c k m) (p : Bank a c k m i j P) (no:¬P (4*a)) (b:j≠2) :
    Answer a c P (2*a+(k+m)) (3*a+(m+1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  refine p.port s (.inl rfl) ?_ (p.f.haveAt _ (by omega) (by omega))
  rintro R w rfl
  refine w.low s (fun v=>v.1.2 (.inl rfl))
    (fun v=>by have :=(p.q _ (by omega)).mp v.1.1;exact no ((this.2.2.2.resolve_left (by omega)).2)) (fun v=>no v.1.1)
    ⟨⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (p.even s (by
    intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩))

end
end Screen.DuoPass.FanFifth
