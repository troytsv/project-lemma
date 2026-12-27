import NearLineMiddleFringeNick
import NearLineMiddleProtectedShiftStart
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem nickB0 (s : Size a c) (f : Frame a c P) (b : i<c-1) (p : P a)
    (o : P (a+1)) (hi : H a c P i%2=1) (n : U a P i%2=0) (u : 1<i) :
    won a c (cut a c P a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have e : U a (cut a c P a) i + 1=U a P i :=dPop (by omega) (by omega) (by omega) p
  have v : H a c (cut a c P a) i=H a c P i:=cPop (by omega) (by omega)
  intro loss
  apply (recursion.mp loss).2
  refine ⟨i,(lowLaw s _ (f.keep (by omega)) _ b).mpr ⟨by omega,by omega,.inl ⟨?_,1,u,
    ⟨survives o (by omega) (by omega),?_⟩,rfl⟩⟩⟩
  · unfold T;rw [pop0 (by intro z l v p;have :=p.2;unfold D at this;omega)]
  intro j v p;have :=p.2;unfold D at this;omega

theorem nickPos (s : Size a c) (f : Frame a c P) (p : P (2*a)) (last : P (2*a-1))
    (n : U a P (c-2)%2=1) (v : T a P (c-2)%2=0)
    (b:2*a<x) (t:x<2*a+(c-2)) (q:P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have e : U a (cut a c P x) (c-2)=U a P (c-2):=cPop (by omega) (by omega)
  have j : T a (cut a c P x) (c-2)+1=T a P (c-2):=dPop (by omega) (by omega) (by omega) q
  have l:=survives (a:=a) (c:=c) (x:=x) last (by omega) (by omega)
  have d:=Guarded.lastH s l
  intro loss
  exact (recursion.mp loss).2 ⟨_,(lowLaw s _ (f.keep (by omega)) (c-2) (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨survives p (by omega) (by omega),by omega,d,l⟩⟩⟩

theorem nickNear (s : Size a c) (f : Frame a c P)
    (roof : ∀ z,P z → z<2*a+k a c ∨ 3*a≤z ∧ z<4*a-(c-1))
    (zero : P a) (c0 : P (2*a)) (eb : above a P%2=1) (lo:1≤i) (hi:i<c-2)
    (p:P (a+i)) (n:T a P i%2=1) : pair a c P (a+i) (2*a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have b : above a (cut a c P (a+i))+1=above a P:=dPop (by omega) (by omega) (by omega) p
  have e : above a (duo a c P (a+i) (2*a))=above a (cut a c P (a+i)):=cPop (by omega) (by omega)
  have t : T a (cut a c P (a+i)) a=T a P i :=by
    unfold T;rw [NearRim.popAdd _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z b v q;have :=roof _ q.1;have :=q.2;unfold D at this;omega),
      Nat.add_zero,cPop (by omega) (by omega)]
  have d : T a (duo a c P (a+i) (2*a)) a+1=T a (cut a c P (a+i)) a:=
    dPop (by omega) (by omega) (by omega) (survives c0 (by omega) (by omega))
  refine both p c0 (by omega) (by omega) (by omega)
    ((common s).hall.near (duoFrame f (by omega) (by omega)) ?_
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr zero)
      (fun q=>q.2 (.inl rfl)) (by omega) (by omega))
  intro z q;have :=roof _ q.1.1;have :=q.2;unfold D at this;omega

end
end NearPass.Index
