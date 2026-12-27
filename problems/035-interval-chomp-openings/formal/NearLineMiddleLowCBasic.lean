import NearLineMiddleLowCSpec
import NearLineMiddleProtectedB
import NearLineMiddleProtectedExtSpec
import NearLineMiddleHallClose
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem inductionOnBoard (I : Mark)
    (step : ∀ P, I P → (∀ z, P z → z<4*a) ∧ AFree a c P ∧
      ∀ x, a≤x → P x → Answer a c I (cut a c P x))
    (u : I P) : Loss a c off P := by
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    obtain ⟨bound,no,v⟩ := step P u
    apply recursion.mpr
    refine ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases j : x<a
    · exact no _ j ⟨p,h⟩
    rcases v _ (by omega) p with k|⟨y,q,r⟩
    · exact k h
    have := dropSize a c p (4*a) (bound _ p)
    have := dropSize a c q (4*a) (bound _ q.1)
    exact done q (ih _ (by omega) r rfl) h

theorem oneAt {l r : Nat} (p : P x) (l1 : l≤x) (r1 : x<r) (l2 : l≤y) (r2 : y<r)
    (m : pop P l r=1) (q : P y) : x=y := by
  have o := popDrop (Q:=fun i => P i ∧ i≠x) l1 r1 p (fun _ _ _ => Iff.rfl)
  by_cases k : x=y
  · exact k
  exact False.elim (popVoid (show pop (fun i => P i ∧ i≠x) l r=0 by omega) l2 r2 ⟨q,Ne.symm k⟩)

theorem aQuiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Frame a c P)
    (w : P a) (rule : ∀ x, x<c-1 → H a c P x=1 → P (2*a-1) →
      U a P x%2=0 ∨ T a P x%2=0) : AFree a c P := by
  apply classify s ll hl u
  · rintro i r ⟨n,_,⟨_,b,_,m,o⟩|⟨_,z,h,d⟩⟩
    · exact m.2 0 (by omega) w
    have := rule i r h d; omega
  intro _ _ t
  obtain ⟨b,_,v,o,_⟩ := t.minOdd; exact v.2 0 (by omega) w

theorem lowQuiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Frame a c P)
    (w : P a) (guard : P (2*a-1) → P (2*a-2)) (n : U a P (c-2)%2=0) :
    AFree a c P := by
  have := s.offset; have := s.width
  apply aQuiet s ll hl u w
  intro i r h d
  by_cases t : i=c-2
  · subst i; exact .inl n
  have := oneAt (guard d) (l:=a+k a c+i) (r:=2*a) (by unfold k; omega) (by omega)
    (by unfold k; omega) (by omega) h d
  omega

theorem nearPair (s : Size a c) (hh : HallLaw a c) (f : Frame a c P)
    (bound : ∀ i, P i → i<2*a+k a c ∨ 3*a≤i ∧ i<3*a+k a c)
    (n : above a P%2=0) (o : T a P a%2=0)
    (l : 2*a≤x) (r : x<3*a) (p : P x) (q : P (2*a)) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨y,i,j,q',d,e⟩ : ∃ y, 2*a≤y ∧ y<3*a ∧ P y ∧ y≠x ∧ (x=2*a ∨ y=2*a) := by
    by_cases g : x=2*a
    · obtain ⟨y,m,h,t,k⟩ := popOther l (by omega) p o
      exact ⟨y,m,by omega,t,k,.inl g⟩
    exact ⟨2*a,by omega,by omega,q,Ne.symm g,.inr rfl⟩
  have w : T a (duo a c P x y) a + 2=T a P a :=
    duoCount p q' (by omega) l (by omega) i (by omega) (by omega) c
  have v : above a (duo a c P x y)=above a P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have b0 := Hall.forced (i:=0) s f q (by omega) (by omega) (by omega) (by unfold k; omega)
  refine done (survives q' d (by omega))
    (hh.near (P:=duo a c P x y) (duoFrame f (by omega) (by omega)) ?_
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr b0) ?_ (by omega) (by omega))
  · intro z t
    have h := bound _ t.1.1
    unfold k at h ⊢; unfold duo cut D at t; omega
  intro t; unfold duo cut D at t; omega

theorem hitLow (s : Size a c) (ll : LowLaw a c) (f : Frame a c P)
    (n : U a P x%2=0) (u : x<c-1) (h : H a c P x=1) (last : P (2*a-1))
    (v : i<x) (p : P (a+i)) (one : P (a+1)) (zero : P (2*a))
    (z : i=0 ∨ T a P i%2=1) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset
  have d : U a (cut a c P (a+i)) x+1=U a P x := dPop (by omega) (by omega) (by omega) p
  have e : H a c (cut a c P (a+i)) x=H a c P x := cPop (by omega) (by unfold k; omega)
  have t : T a (cut a c P (a+i)) x=T a P i := by
    unfold T
    rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z l' r' q; unfold cut D at q; omega),Nat.add_zero]
    exact cPop (by omega) (by omega)
  intro loss
  apply (recursion.mp loss).2
  refine ⟨x,(ll _ (f.keep (x:=a+i) (by omega)) x u).mpr ⟨by omega,by omega,?_⟩⟩
  by_cases j : i=0
  · subst i
    left
    have high : 1<x := by
      by_cases m : x=1
      · subst x
        have := popSingle (P:=P) (l:=a) (r:=a+1) (by omega) (by omega) p
          (fun _ _ _ _ => by omega)
        unfold U at n; omega
      omega
    exact ⟨t.trans (pop0 (by intro z l r; omega)),1,high,
      ⟨survives one (by omega) (by omega),by intro i l q; exact q.2 (.inl (by omega))⟩,rfl⟩
  exact .inr ⟨survives zero (by omega) (by omega),by omega,by omega,
    survives last (by omega) (by omega)⟩

#print axioms hitLow

end
end NearPass.LowC
