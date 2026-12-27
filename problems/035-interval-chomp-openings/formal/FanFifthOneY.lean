import FanFifthSouth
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

def solo (a k u:Nat) (P:Board) : Board := fun z=>P z ∧ (z≤4*a ∨ z=4*a+k+u)

theorem Wave.one (s : Bounds a c k m) (p : Wave a c k m P) (l:5≤u) (b:u≤m-2) (pt:P (4*a+k+u)) :
    Shift a c k m u (solo a k u P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=solo a k u P
  have z (i) (g:i≤4*a): R i ↔ P i:=and_iff_left (.inl g)
  have f:Room a c (3*a) R:=by
    refine ⟨⟨⟨fun _ v=>p.f.ok.1 _ v.1,?_⟩,fun _ l h=>(z _ (by omega)).mpr (p.f.gen _ l h)⟩,
      fun _ l h=>(z _ (by omega)).mpr (p.f.haveAt _ l h)⟩
    rintro y ⟨v,g⟩ x d e h
    refine ⟨p.f.ok.2 y v x d e h,?_⟩
    have :=(Gap.physicalD s.region).mpr ⟨e,h⟩;unfold D at this;omega
  have w:R (4*a+k+u):=⟨pt,.inr rfl⟩
  refine ⟨⟨f,by omega,b,(z _ (by omega)).mpr p.q0,fun v=>p.q1 v.1,
    (z _ (by omega)).mpr p.q2,(z _ (by omega)).mpr p.a0,
    fun _ l h=>GapPass.covered s f w l h,fun _ l h v=>p.hm _ l h v.1,
    fun _ v=>v.2,w⟩,?_,(z _ (by omega)).mpr p.b,fun v=>p.e v.1,?_⟩
  · rw [massEq (a:=a) (k:=k) (P:=R) (Q:=P) m (fun _ _=>z _ (by omega)),p.odd s]
  intro j l h e;change R (3*a+j) ↔ R (3*a+(j+1));rw [z _ (by omega),z _ (by omega),p.twin j l (by omega) e]

theorem Wave.two (s : Bounds a c k m) (p : Wave a c k m P) (l:5≤u) (b:u≤m-2) (pt:P (4*a+k+u)) :
    Answer a c P (3*a+2) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have o:=p.one s l b pt
  have g:=o.toLine.presentTwo s (by omega) o.present o.odd
  refine ⟨p.q2,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  rw [show Interval.duo a c P (3*a+2) (3*a+(m+1))=
    Interval.duo a c (solo a k u P) (3*a+2) (3*a+(m+1)) by
      funext z;apply propext
      exact ⟨fun t=>⟨⟨⟨t.1.1,.inl ((p.tail _ t.1.1).resolve_right fun v=>t.2 (by unfold D;omega))⟩,
        t.1.2⟩,t.2⟩,fun t=>⟨⟨t.1.1.1,t.1.2⟩,t.2⟩⟩]
  exact g.2.2

theorem Wave.aZero (s : Bounds a c k m) (p : Wave a c k m P) : Answer a c P (4*a) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=Interval.duo a c P (4*a) (3*a+(m+1))
  have z (i) (g:i<4*a) (h:i≠3*a+(m+1)): R i ↔ P i:=
    ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have cp (z) (h:R z):z≤4*a := by
    exact (p.tail z h.1.1).resolve_right (fun w=>h.2 (by unfold D;omega))
  have endV:pop (CrestPass.hole a R) (m+1) (k+1)=1:=by
    apply popSingle (x:=m+1) (by omega) (by omega)
    · exact fun h=>h.2 (.inl rfl)
    intro i a₁ a₂ t
    apply Classical.byContradiction;intro g
    exact t ((z _ (by omega) (by omega)).mpr (p.center _ (by omega) (by omega)))
  have n:R (2*a+(k+m)):=(z _ (by omega) (by omega)).mpr (p.f.haveAt _ (by omega) (by omega))
  refine ⟨p.a0,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,
    Sound.read (P:=R) s ⟨(p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ g=>(z _ (by omega) (by omega)).mpr (p.f.haveAt _ (by omega) (by omega)),
      fun _ w=>p.tail _ w.1.1,fun v=>v.1.2 (.inl rfl),
      (z _ (by omega) (by omega)).mpr p.q0,fun v=>p.q1 v.1.1,fun _=>(z _ (by omega) (by omega)).mpr p.q2,
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.qh _ b h),
      fun _ b h=>(z _ (by omega) (by omega)).mpr (p.h _ b h),fun _ b h v=>p.hm _ b h v.1.1⟩ cp (by omega) ?_⟩
  rw [meterEq (a:=a) (k:=k) (P:=R) (Q:=P) m (fun _ _=>z _ (by omega) (by omega)),p.level s,
    faint,onB.mpr n,endV];rfl

end
end Screen.DuoPass.FanFifth
