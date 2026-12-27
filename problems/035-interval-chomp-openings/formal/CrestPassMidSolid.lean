import CrestPassMidAperture
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow.Shore
structure Solid (a c k m : Nat) (P : Board) : Prop extends Deck a c k m P where
  openY : Aperture a k P
  awake : ¬goodAt a c off P (4*a-1)
  balance : ∀ x, 4*a+3≤x → x≤4*a+k+3 → P x → ¬Flag a k (cut a c P x) →
    Head a m (cut a c P x) ∨
      (P (5*a-1) ∧ (P (4*a+k+2) → little a m P+2≤spare a k m P))

variable (s : Bounds a c k m) (h : Solid a c k m P)
include s h

theorem Solid.turn (l:4*a+3≤x) (u:x≤4*a+k+3) (p:P x)
    (v:¬Flag a k (cut a c P x)) (onY:P (5*a-1))
    (t:late a k P%2=1)
    (l':4*a+3≤y) (u':y≤4*a+k+2) (q:cut a c P x y) (away:¬duo a c P x y (4*a+k+2))
    (enough:little a m (duo a c P x y)+1≤spare a k m (duo a c P x y)) :
    Solid a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P x y
  have low(z) (b:z≤4*a+1) (r:P z):R z:=⟨⟨r,by unfold D;omega⟩,by unfold D;omega⟩
  have high(z) (b:4*a+k+4≤z) (r:z≤5*a+1) (p:P z):R z:=
    ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  have f:Room a c (4*a+1) R :=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l r=>low _ (by omega) (h.f.haveAt _ l r)⟩
  have cap(z) (q:R z) : z≤5*a+1:=h.cap _ q.1.1
  have odd : pop R (4*a+3) (5*a)%2=1 := by
    have g:x≠y:=fun e=>q.2 (.inl e)
    have :=dropTwo (a:=a) (c:=c) (b:=5*a) p q.1 g l (by omega) l' (by omega) (by omega) (by omega)
    have :=h.odd;unfold R;omega
  have d:Deck a c k m R:=⟨⟨⟨f,fun z p l=>by have :=cap z p;omega⟩,low _ (by omega) h.head,
    fun q=>h.miss q.1.1,high _ (by omega) (by omega) h.point⟩,fun p=>h.no p.1.1,cap,odd,enough⟩
  have o:late a k R%2=1:=by
    unfold late;rw [popEq (Q:=P) (by intro z l v;exact ⟨fun p=>p.1.1,high _ l (by omega)⟩)]
    exact t
  have tip:R (5*a-1):=high _ (by omega) (by omega) onY
  have e : pop R (4*a+k+2) (5*a-1)%2=0:=by
    unfold late at o
    rw [show 5*a=5*a-1+1 by omega,grow _ (by omega),bit1 tip] at o
    rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
      pop0 (by
        intro z l u p
        by_cases b:z=4*a+k+2
        · subst z;exact away p
        rw [show z=4*a+k+3 by omega] at p;exact v (.inl p.1))]
    omega
  exact ⟨d,.inr o,(d.highH s e).reject,fun _ _ _ _ _=>.inr ⟨tip,fun p=>False.elim (away p)⟩⟩

omit s h in
theorem slack (s : Bounds a c k m) (l:4*a+3≤x) (u:x≤4*a+k+3) (p:P x)
    (l':4*a+3≤y)  (q:cut a c P x y)
    (caseY:(y=4*a+k+2 ∧ little a m P+2≤spare a k m P) ∨
       (y≤4*a+m ∧ little a m P+1≤spare a k m P)) :
    little a m (duo a c P x y)+1≤spare a k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=cut a c P x
  let T:=duo a c P x y
  have sl:spare a k m P≤spare a k m R+1 := by
    unfold spare
    by_cases r:4*a+m+1≤x ∧ x<4*a+k-2
    · exact Nat.le_of_eq (popDrop (Q:=R) r.1 r.2 p (by
        intro z l v;unfold R cut;apply and_congr_right;intro _;unfold D;omega)).symm
    rw [popEq (Q:=P) (P:=R) (by intro z l v;apply and_iff_left;unfold D;omega)];omega
  have dl:little a m R≤little a m P := by
    unfold little
    by_cases r:x<4*a+m+1
    · have :=popDrop (Q:=R) l r p (by intro z l v;unfold R cut;apply and_congr_right;intro _;unfold D;omega)
      omega
    rw [popEq (Q:=P) (P:=R) (by intro z l v;apply and_iff_left;unfold D;omega)];omega
  have sp:spare a k m T=spare a k m R:=by
    apply popEq;intro z l v;unfold T duo;apply and_iff_left;unfold D;omega
  change little a m T+1≤spare a k m T
  rcases caseY with ⟨e,b⟩|⟨e,b⟩
  · have d:little a m T=little a m R:=by
      apply popEq;intro z l v;unfold T duo;apply and_iff_left;unfold D;omega
    omega
  have d:little a m T+1=little a m R:=popDrop (P:=R) (Q:=T) l' (by omega) q
    (by intro z l v;unfold T duo;apply and_congr_right;intro _;unfold D;omega)
  omega

#print axioms Solid.turn
#print axioms slack

end
end Screen.DuoPass.Middle
