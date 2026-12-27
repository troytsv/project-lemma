import FanFifthWater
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

theorem Wave.level (s : Bounds a c k m) (p : Wave a c k m P) : meter a k P (m-2)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q:=p.odd s;unfold mass at q;unfold meter
  rw [Rim.popAdd _ (j:=3*a+3) (by omega) (by omega),
    Rim.popAdd _ (l:=3*a+k+2) (j:=3*a+k+3) (by omega) (by omega),
    popSingle (by omega) (by omega) p.q2 (by intro;intros;omega),
    popSingle (l:=3*a+k+2) (by omega) (by omega) (show P (3*a+k+2) by
      rw [Nat.add_assoc];exact p.h _ (by omega) (by omega)) (by intro;intros;omega)]
  omega

theorem Wave.south (s : Bounds a c k m) (p : Wave a c k m P) (v:P x) (l:4*a<x) :
    Answer a c P x (2*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨b,h⟩:=(p.tail _ v).resolve_left (by omega)
  let R:=Interval.duo a c P x (2*a+(k+m))
  have z (i) (g:i<3*a+k+m) (w:i≠2*a+(k+m)) : R i ↔ P i:=
    ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have gone:¬R (2*a+(k+m)):=fun v=>v.2 (.inl rfl)
  refine ⟨v,⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,Pool.loss (P:=R) s
    ⟨⟨(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ g=>(z _ (by omega) (by omega)).mpr (p.f.haveAt _ (by omega) (by omega)),
      fun _ w=>p.tail _ w.1.1,fun v=>v.2 (by unfold D;omega),
      (z _ (by omega) (by omega)).mpr p.q0,fun v=>p.q1 v.1.1,fun _=>(z _ (by omega) (by omega)).mpr p.q2,
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.qh _ b h),
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.h _ b h),fun _ b h v=>p.hm _ b h v.1.1⟩,
      (z _ (by omega) (by omega)).mpr p.q2,
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.center _ b h),?_,?_,?_⟩⟩
  · rw [meterEq (a:=a) (k:=k) (P:=R) (Q:=P) m (fun _ _=>z _ (by omega) (by omega)),p.level s,
      faint,offB.mpr gone];rfl
  · intro n;refine ⟨(z _ (by omega) (by omega)).mpr p.b,fun v=>p.e v.1.1,?_,
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.high _ b h)⟩
    intro j b h e;rw [z _ (by omega) (by omega),z _ (by omega) (by omega),p.twin j b h e]
  have g:=popDrop (Q:=R) b (by omega: x<4*a+k+(m-2)+1) v (by
    intro z c d;unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega)
  have :=p.oddY;omega

theorem Wave.enter (s : Bounds a c k m) (p : Wave a c k m P) (v:P x) (l:3*a+3≤x) (t:x≤3*a+(m-2) ∨ 3*a+k+3≤x ∧ x≤3*a+k+(m-2))
    (e:pop (cut a c P x) (4*a+k+5) (4*a+k+(m-2)+1)%2=0) :
    Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=Interval.duo a c P x (4*a)
  have z (i) (g:i<4*a) : R i ↔ P i ∧ i≠x:=by
    unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega
  have n:R (2*a+(k+m)):=(z _ (by omega)).mpr ⟨p.f.haveAt _ (by omega) (by omega),by omega⟩
  refine ⟨v,⟨p.a0,by unfold D;omega⟩,Pool.loss (P:=R) s
    ⟨⟨(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ g=>(z _ (by omega)).mpr ⟨p.f.haveAt _ (by omega) (by omega),by omega⟩,
      fun _ w=>p.tail _ w.1.1,fun v=>v.2 (.inl rfl),
      (z _ (by omega)).mpr ⟨p.q0,by omega⟩,fun v=>p.q1 v.1.1,fun _=>(z _ (by omega)).mpr ⟨p.q2,by omega⟩,
      fun _ b h=>(z _ (by omega)).mpr ⟨p.qh _ b h,by omega⟩,
      fun _ b h=>(z _ (by omega)).mpr ⟨p.h _ b h,by omega⟩,fun _ b h v=>p.hm _ b h v.1.1⟩,
      (z _ (by omega)).mpr ⟨p.q2,by omega⟩,
      fun _ b h=>(z _ (by omega)).mpr ⟨p.center _ b h,by omega⟩,?_,
      fun h=>False.elim (h n),?_⟩⟩
  · rw [faint,onB.mpr n,show space true=0 from rfl]
    have g:=meterLoss (Q:=R) s v (by omega) (fun _ _=>z _ (by omega))
    have :=p.level s;omega
  rw [popEq (Q:=cut a c P x)];exact e
  intro z l h;exact ⟨fun v=>v.1,fun v=>⟨v,by unfold D;omega⟩⟩

end
end Screen.DuoPass.FanFifth
