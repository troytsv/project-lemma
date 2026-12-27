import EdgeFifthNorth
import DuoPassYRise
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

structure Last (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ (z≠k+m-1 ∨ P (4*a)))
  cap : ∀ z, P z → z≤4*a

theorem Last.loss (s : Bounds a c k m) (p : Last a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have z := (p.q 0 (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩
  have e : pop (CrestPass.hole a P) (m+1) (k+1)=0 := by
    exact pop0 fun j l u x=>x ((p.q j (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩)
  refine readBoard s.toSize s.e (by omega) p.f z p.cap (by omega) ?_
  intro n t b w _
  rw [e] at w
  have key : t=7 := by simp [rim] at w; omega
  let v := ink P (4*a)
  have top : joint a k P m=first := by
    simp only [joint,first,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k]
    exact ⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,p.f.haveAt _ (by omega) (by omega),
      fun h=>((p.q _ (by omega)).mp h).2.1 rfl,p.f.haveAt _ (by omega) (by omega)⟩
  have prev : joint a k P (m-1)=⟨true,true,v,true⟩ := by
    simp only [joint,Joint.mk.injEq,onB]
    rw [Nat.add_assoc (3*a) k]
    refine ⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,p.f.haveAt _ (by omega) (by omega),
      Bool.eq_iff_iff.mpr ?_,p.f.haveAt _ (by omega) (by omega)⟩
    unfold v
    rw [onB,onB,p.q _ (by omega)]
    exact ⟨fun h=>h.2.2.resolve_left (by omega),fun h=>⟨by omega,by omega,.inr h⟩⟩
  have base : joint a k P 1=behindH := by
    simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k]
    exact ⟨fun h=>((p.q _ (by omega)).mp h).1 rfl,p.f.haveAt _ (by omega) (by omega),
      (p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,p.f.haveAt _ (by omega) (by omega)⟩
  have rest (j) (l : 2≤j) (u : j≤m-2) : joint a k P j=solid := by
    simp only [joint,solid,Joint.mk.injEq,onB]
    rw [Nat.add_assoc (3*a) k]
    exact ⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,p.f.haveAt _ (by omega) (by omega),
      (p.q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩,p.f.haveAt _ (by omega) (by omega)⟩
  rw [header,key,b,top,show 3+2*n+2=m-1 by omega,prev,rest _ (by omega) (by omega)]
  refine constant (v:=solid) ?_ ?_ base (fun j h d=>rest j h (by omega))
  all_goals unfold v;cases ink P (4*a) <;> decide +kernel

theorem Last.pair (s : Bounds a c k m) (p : Last a c k m P) :
    Last a c k m (Interval.duo a c P (3*a+(k+m-1)) (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine ⟨kept s.toSize p.f (by omega) (by omega),?_,fun z g=>p.cap _ g.1.1⟩
  intro z h
  simp only [Interval.duo,cut,p.q z h,D]
  constructor
  · rintro ⟨⟨⟨a,b,_⟩,d⟩,_⟩;exact ⟨a,b,.inl (by omega)⟩
  rintro ⟨a₁,a₂,d|d⟩
  · exact ⟨⟨⟨a₁,a₂,.inl d⟩,by omega⟩,by omega⟩
  exact False.elim (d.2 (.inl trivial))
#print axioms Last.loss
#print axioms Last.pair
end
end Screen.DuoPass.EdgeFifth
