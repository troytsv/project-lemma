import NearLineMiddleProtectedHingeLock
import NearLineMiddleProtectedHingeWide
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

theorem Shift.panel (s : Size a c) (u : Shift a c l w P) : Panel a c l w (c-1+w) P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.low;have := u.lt;have := u.high;have := u.even;have := u.odd
  have ke : k a c=a+1-c := rfl
  have r : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+(c-1+w)) := by
    intro z h v;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
    rw [u.row _ (by omega)];omega
  have ct : above a P+1=2*a-a := cutCount (x:=a+(c-1+w)) (by omega) (by omega) r
  refine ⟨u.toFrame,u.high,by omega,by omega,by omega,
    fun i v=>(u.row i (by omega)).mpr (by omega),
    fun z h v=>(r _ (by omega) v).mpr (by omega),by omega,?_,?_,u.odd,u.point,by omega,
    fun i v=>(u.row _ (by omega)).mpr (by omega),fun i h v=>(u.row _ v).mpr (by omega),
    fun j=>(u.row _ (by omega)).mp j rfl,u.low,u.even,u.lt,u.pairsD⟩
  · intro z h v;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h;rw [u.cols _ (by omega)];omega
  intro z h v;have := u.bound _ v;omega

theorem Panel.pairD (s : Size a c) (u : Panel a c l w t P)
    (hI : ∀ Q, (∀ z,Q z → P z) → I Q) (p : P x) (j : 3*a≤x) (d : x≠3*a+w) :
    Answer a c (More a c l w I) (cut a c P x) := by
  have := s.width;have := s.offset;have := u.rem;have := u.pair;have := u.lt
  have := u.fourth _ j p
  obtain ⟨y,b,v,m,q,r,e⟩:=u.aligned.mate p (by omega) (by omega) (by omega)
  let Q := duo a c P y (y+1)
  have same (z : Nat) (h : z<y) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine Anchor.again q r (by omega) (by omega) (by omega) e
    ⟨t,⟨duoFrame u.toFrame (by omega) (by omega),u.lt,u.lo,u.hi,u.odd,
     fun i h=>(same _ (by omega)).mpr (u.low _ h),
     fun i h v=>(same _ (by omega)).mpr (u.full _ h v),?_ ,
     fun z b' h=>(same _ (by omega)).trans (u.right _ b' h),
     fun z j p=>u.fourth _ j p.1.1,u.rem,(same _ (by omega)).mpr u.top,u.span,
     fun i h=>(same _ (by have := u.hi;omega)).mpr (u.start _ h),
     fun i h v=>(same _ (by omega)).mpr (u.post _ h v),fun p=>u.hole p.1.1,
     u.near,u.pair,u.below,u.aligned.drop (i:=y) (by omega) ?_ m⟩,hI _ (fun _ p=>p.1.1)⟩
  · unfold above;rw [popEq (Q:=P) (fun _ _ _=>same _ (by omega))];exact u.even
  intro z h g;rw [duoBefore (by omega) (by omega)]

#print axioms Shift.panel
#print axioms Panel.pairD
end
end NearPass.Hinge
