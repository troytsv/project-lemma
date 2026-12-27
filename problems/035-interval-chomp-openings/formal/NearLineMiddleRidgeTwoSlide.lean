import NearLineMiddleRidgeTwoFourth
import NearLineMiddleAnchorPenTrailClose
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor Anchor.Pen Two
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1600000



structure Slide (a c t : Nat) (P R : Board) : Prop extends Frame a c P where
  reg : Regular a c 1 t R
  row : ∀ z,a≤z → z<2*a → (P z ↔ z<a+k a c+t ∨ z=a+k a c+t+1)
  eq : ∀ z,2*a≤z → (P z ↔ R z)

theorem Slide.get (s : Size a c) (f : Slide a c t P R) (l : a≤z) (u : z<a+k a c+t) :
    P z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  exact (f.row _ l (by omega)).mpr (.inl u)

theorem Slide.eb (s : Size a c) (f : Slide a c t P R) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  unfold above
  rw [Gap.add _ (j:=a+k a c+t) (by omega) (by omega),popfull (fun _ l v=>f.get s l v),
    popSingle (x:=a+k a c+t+1) (by omega) (by omega) ((f.row _ (by omega) (by omega)).mpr (by omega))
      (fun _ h v p=>by have :=(f.row _ (by omega) v).mp p;omega)]
  omega

theorem Slide.last (s : Size a c) (f : Slide a c t P R) : ¬P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  intro p;have :=(f.row _ (by omega) (by omega)).mp p;omega

theorem Slide.bound (f : Slide a c t P R) (z) (p : P z) : z<2*a+k a c+t := by
  have :=f.reg.low
  by_cases d : z<2*a
  · omega
  have q :=(f.eq _ (by omega)).mp p
  have :=f.reg.bound z q
  have w : z≠2*a+k a c+t :=fun e=>f.reg.empty (e ▸ q)
  omega

theorem Slide.sameT (f : Slide a c t P R) (i : Nat) : T a P i=T a R i :=
  popEq (fun z l _=>f.eq z l)

theorem Slide.returning (s : Size a c) (f : Slide a c t P R) (d : 0<x) (v : x≤t)
    (l : x<y) (h : y<k a c+t) (o : T a P x%2=1) (u : x=t ∨ y<t) (b : 1<x)
    (g : F a c (duo a c P (a+x) (a+y))%2=0) : Loss a c off (duo a c P (a+x) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  let Q:=duo a c P (a+x) (a+y)
  let S:=duo a c R (a+x) (a+y)
  have eq (z) (l : 2*a≤z) : Q z ↔ S z := by
    unfold Q S;rw [duoEq,duoEq,f.eq z l]
  have low (z) (l : a≤z) (u : z<a+k a c+t) : Q z ↔ S z := by
    unfold Q S
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.row _ l (by omega),
      f.reg.row _ l (by omega)];omega
  have m : Ret a c 1 t S :=f.reg.toTrail.back s d v l (by omega)
    (by rwa [←f.sameT]) (.inl ⟨rfl,by omega⟩) (.inl ⟨rfl,.inl (by omega)⟩)
    (by change F a c S%2=0;unfold F;rw [popEq (Q:=Q) (fun _ _ _=>(eq _ (by omega)).symm)];exact g)
  have n : above a Q+2=above a P :=duoCount (f.get s (by omega) (by omega)) (f.get s (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  apply ret s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s) (P:=Q) (b:=1) (w:=t)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p=>by have :=f.bound _ p.1.1;omega,
    rfl,by omega,by omega,by omega,fun p=>f.last s p.1.1,(low _ (by omega) (by omega)).mpr m.zero,
    (eq _ (by omega)).mpr m.origin,(low _ (by omega) (by omega)).mpr m.hold,
    by intro z l h;omega,?_,?_,?_,g,?_⟩
  · unfold U;rw [popEq (Q:=S) (fun _ l u=>low _ l (by omega))];exact m.low
  · unfold H;rw [popSingle (x:=a+k a c+t+1) (by omega) (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.row _ (by omega) (by omega)).mpr (by omega)))
      (fun _ h v p=>by have :=(f.row _ (by omega) v).mp p.1.1;omega)]
  · intro i l h o
    have d : T a Q i=T a S i :=popEq (fun z l _=>eq z l)
    obtain ⟨v,j,p,q,h,m⟩:=m.split _ l h (by omega)
    exact ⟨v,j,(eq _ (by omega)).mpr p,(eq _ (by omega)).mpr q,h,m⟩
  intro i u p j q;exact m.strict _ u ⟨p.1,(eq _ (by omega)).mp p.2⟩ _ ⟨q.1,(eq _ (by omega)).mp q.2⟩

#print axioms Slide.returning
end
end NearPass.Index.Cliff
