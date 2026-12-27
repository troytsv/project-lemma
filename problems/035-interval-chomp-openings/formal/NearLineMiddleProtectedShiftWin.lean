import NearLineMiddleProtectedShift
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor

theorem Shift.play (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Shift a c t P) : Loss a c off P := by
  have := s.width; have := s.offset
  refine solve (Shift a c t) (fun Q h => ?_) u
  have := h.le; have := h.ev
  refine ⟨fun z p => by have := h.bound z p; omega, h.free s ll hl, ?_⟩
  intro z lo p
  have := h.bound z p
  by_cases high : 2*a≤z
  · obtain ⟨i,d,m,g,r,w,pos⟩ := h.beginC.mate p high (by omega) (by omega)
    refine again r w (by omega) (by omega) (by omega) pos (h.restore s (by omega)
      (by omega) (by omega) (by omega) (h.beginB.byEq (by omega) ?_)
      (h.beginC.drop (i:=i) (by omega) ?_ g))
    · intro y l r; exact duoSame (by omega) (by omega) (by omega) (by omega)
    intro y l r; exact duoBefore (by omega) (by omega)
  by_cases low : z<a+t
  · obtain ⟨i,d,m,g,r,w,pos⟩ := h.beginB.mate p lo low (by omega)
    refine again r w (by omega) (by omega) (by omega) pos (h.restore s (by omega)
      (by omega) (by omega) (by omega) (h.beginB.drop (i:=i) (by omega) ?_ g)
      (h.beginC.restrict (i:=i+a) (by omega) ?_ (by omega)))
    · intro y l r; exact duoBefore (by omega) (by omega)
    intro y l r; rw [duoEq]; apply and_congr_right; intro _; unfold D; omega
  have d := h.low; have g := h.high
  have sum : pop Q (a+t) (2*a)%2=0 := by
    rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega)]; omega
  obtain ⟨i,j,e,pos⟩ := arrange p (by omega) (by omega) sum
  have ⟨m,n,b,r,w,_⟩ := e
  have left := fun x (l : a+t≤x) (v : x≤2*a) => e.left (a:=a) (c:=c) l v (by omega)
  have right := fun x (l : a+t≤x) (v : x≤2*a) => e.right (a:=a) (c:=c) l v (by omega) sum
  refine again r w (by omega) (by omega) (by omega) pos
    ⟨duoFrame h.toFrame (by omega) (by omega), h.le,h.ev,fun _ q=>h.bound _ q.1.1,
      h.beginB.byEq (by omega) ?_, h.beginC.byEq (by omega) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y l r; exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro y l r; exact duoSame (by omega) (by omega) (by omega) (by omega)
  · have := left (a+(c-2)) (by omega) (by omega); omega
  · have := right (a+(c-2)) (by omega) (by omega); omega
  · have := right (2*a-2) (by omega) (by omega); have := h.last; omega
  · have := left (a+(c-2)) (by omega) (by omega); have := left (a+c) (by omega) (by omega)
    have := h.wall
    have := Gap.add Q (l:=a+t) (j:=a+(c-2)) (r:=a+c) (by omega) (by omega)
    have := Gap.add (duo a c Q i j) (l:=a+t) (j:=a+(c-2)) (r:=a+c) (by omega) (by omega)
    omega
  intro y l v o
  have e' := h.align y l v (left _ (by omega) (by omega) o)
  have := right (a+k a c+y) (by unfold k; omega) (by unfold k; omega)
  unfold H at *; omega

#print axioms Shift.play
end
end NearPass.Guarded
