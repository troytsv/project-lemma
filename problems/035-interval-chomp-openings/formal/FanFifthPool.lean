import FanFifthSound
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
theorem meterEq (m : Nat)
    (eq : ∀ z, (3*a+2≤z ∧ z≤3*a+(m-2)) ∨ (3*a+k+2≤z ∧ z≤3*a+k+(m-2)) →
       (P z ↔ Q z)) : meter a k P (m-2)=meter a k Q (m-2) :=
  by
    unfold meter
    rw [popEq (Q:=Q) (fun z l u=>eq z (.inl (by omega))),popEq (P:=P) (Q:=Q) (fun z l u=>eq z (.inr (by omega)))]

theorem meterLoss (s : Bounds a c k m) (pt : P x)
    (q : (3*a+2≤x ∧ x≤3*a+(m-2)) ∨ (3*a+k+2≤x ∧ x≤3*a+k+(m-2)))
    (eq : ∀ z, (3*a+2≤z ∧ z≤3*a+(m-2)) ∨ (3*a+k+2≤z ∧ z≤3*a+k+(m-2)) →
      (Q z ↔ P z ∧ z≠x)) : meter a k Q (m-2)+1=meter a k P (m-2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold meter
  rcases q with q|q
  · have d:=popDrop (Q:=Q) (l:=3*a+2) (r:=3*a+(m-2)+1) (by omega) (by omega)
      pt (fun z l u=>eq _ (.inl (by omega)))
    rw [popEq (Q:=P) (l:=3*a+k+2)];omega
    intro z l u;rw [eq _ (.inr (by omega)),and_iff_left (by omega)]
  have d:=popDrop (Q:=Q) (l:=3*a+k+2) (r:=3*a+k+(m-2)+1) (by omega) (by omega)
    pt (fun z l u=>eq _ (.inr (by omega)))
  rw [popEq (Q:=P) (l:=3*a+2)];omega
  intro z l u;rw [eq _ (.inl (by omega)),and_iff_left (by omega)]


structure Form (a k m : Nat) (P : Board) : Prop where
  b : P (3*a+3)
  e : ¬P (3*a+4)
  twin : ∀ j, 5≤j → j≤m-3 → j%2=1 → (P (3*a+j) ↔ P (3*a+(j+1)))
  high : ∀ j, 3≤j → j≤m-2 → P (3*a+(k+j))

structure Pool (a c k m : Nat) (P : Board) : Prop extends Sound a c k m P where
  two : P (3*a+2)
  center : ∀ j, m<j → j≤k → P (3*a+j)
  ev : meter a k P (m-2)%2=faint a k m P
  strong : ¬P (2*a+(k+m)) → Form a k m P
  calmY : pop P (4*a+k+5) (4*a+k+(m-2)+1)%2=0

theorem Pool.shore (s : Bounds a c k m) (p : Pool a c k m P) : Loss a c off (GapPass.short a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=GapPass.short a P
  have f:Ready a c R:=by
    refine ⟨⟨fun _ v=>p.f.ok.1 _ v.1,?_⟩,fun _ l h=>⟨p.f.gen _ l h,by omega⟩⟩
    rintro y ⟨v,g⟩ x d e h;exact ⟨p.f.ok.2 y v x d e h,by omega⟩
  have z:pop (CrestPass.hole a R) (m+1) (k+1)=0:=by
    apply pop0;intro j b h t;exact t ⟨p.center _ (by omega) (by omega),by omega⟩
  refine Sound.read (P:=R) s ⟨f,fun _ h=>⟨p.d _ h,by omega⟩,fun _ v=>.inl v.2,
    fun v=>p.a0 v.1,⟨p.q0,by omega⟩,fun v=>p.q1 v.1,fun _=>⟨p.two,by omega⟩,
    fun _ l h=>⟨p.qh _ l h,by omega⟩,fun _ l h=>⟨p.h _ l h,by omega⟩,
    fun _ l h v=>p.hm _ l h v.1⟩ (fun _ v=>v.2) (by omega) ?_
  have b : faint a k m R=faint a k m P := by
    unfold faint
    rw [show ink R (2*a+(k+m))=ink P (2*a+(k+m)) by
      apply Bool.eq_iff_iff.mpr;rw [onB,onB];exact and_iff_left (by omega)]
  rw [z,b,meterEq (a:=a) (k:=k) (P:=R) (Q:=P) m (fun _ _=>and_iff_left (by omega)),Nat.zero_add,←p.ev,Nat.mod_mod]

theorem Pool.cover (s : Bounds a c k m) (p : Pool a c k m P) (pt:P (4*a+k+i)) (l:i≤x) (u:x≤k+i) :
    P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact p.f.down s.toSize (by omega) pt (by unfold D;omega)

end
end Screen.DuoPass.FanFifth
