import NearLineMiddlePassIndexThird
import NearLineMiddleAnchorPenGap
namespace NearPass.Apex
open Interval NearRim Band Hall Index
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

structure TwinLow (a c : Nat) (P : Board) extends Frame a c P where
  zero : P a
  first : P (a+1)
  endpt : ∀ z, a+k a c+2≤z → z<2*a → P z
  c0 : P (2*a)
  trap : U a P (c-2)%2=0 ∨ T a P (c-2)%2=0

theorem TwinLow.free (s : Size a c) (v : TwinLow a c P) : AFree a c P := by
  have := s.width; have := s.offset
  have ke : k a c=a+1-c := rfl
  apply classify s (lowLaw s) (Table.highRule s) v.toFrame
  · rintro x l ⟨g,_,⟨_,b,_,m,o⟩|⟨_,u,t,_⟩⟩
    · exact m.2 0 (by omega) v.zero
    by_cases e : x=c-2
    · subst x;have := v.trap;omega
    have m : pop P (2*a-2) (2*a)=2*a-(2*a-2) := popfull (fun _ j h=>v.endpt _ (by omega) h)
    unfold H at t
    rw [Gap.add _ (j:=2*a-2) (by omega) (by omega)] at t;omega
  intro _ _ h
  obtain ⟨b,_,m,o,_⟩ := h.minOdd
  exact m.2 0 (by omega) v.zero

theorem TwinLow.atZero (s : Size a c) (v : TwinLow a c P) :
    Index.Quiet a c P a := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  apply refute (y:=2)
  apply (lowLaw s _ (v.toFrame.keep (by omega)) _ (by omega)).mpr
  have h : H a c (cut a c P a) 2=2*a-(a+k a c+2) :=
    popfull (fun _ j t=>survives (v.endpt _ j t) (by omega) (by omega))
  have m : MinB a (cut a c P a) 1 :=
    ⟨survives v.first (by omega) (by omega),fun _ l p=>p.2 (.inl (by omega))⟩
  refine ⟨by rw [leastU m],by omega,.inl ⟨?_,1,by omega,m,rfl⟩⟩
  exact pop0 (by intro z j t p;have := p.2;unfold D at this;omega)

theorem takeP (s : Size a c) (f : Frame a c P) (w : U a P (c-2)%2=1)
    (q : T a P (c-2)%2=1) (h : P (2*a)) (p : P (2*a-1)) :
    ¬Loss a c off P := by
  have := s.width;have := s.offset
  have he : H a c P (c-2)=1 :=
    popSingle (by unfold k;omega) (by omega) p (by intro z j t;unfold k at j;omega)
  intro v;apply (recursion.mp v).2
  exact ⟨_,(lowLaw s _ f _ (by omega : c-2<c-1)).mpr ⟨w,by omega,.inr ⟨h,q,he,p⟩⟩⟩

structure Thin (a c t : Nat) (P : Board) extends Frame a c P where
  lo : 2≤t
  ne : t≠3
  hi : t<c-2
  row : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+3 ∧ z≠a+t)
  c0 : P (2*a)
  only : ∀ z, P z → 2*a<z → 2*a+k a c+3≤z ∧ 2*a+k a c+t≤z ∧ z<3*a
  even : F a c P%2=0

theorem Thin.hit (f : Thin a c t P) (l : a≤x) (h : x<2*a)
    (d : x≠a+3) (e : x≠a+t) : P x := (f.row _ l h).mpr ⟨d,e⟩

theorem Thin.bound (s : Size a c) (f : Thin a c t P) (z : Nat) (p : P z) : z<3*a := by
  have := s.width
  by_cases l : 2*a<z
  · exact (f.only _ p l).2.2
  omega

theorem Thin.count (s : Size a c) (f : Thin a c t P)
    (l : 3<i) (h : t<i) (r : i≤a) : U a P i+2=i := by
  have := s.width;have := s.offset;have := f.ne
  unfold U
  rcases (show t<3 ∨ 3<t by omega) with d|d
  · rw [Gap.add _ (j:=a+3) (by omega) (by omega)]
    have g := cutCount (P:=P) (l:=a) (r:=a+3) (x:=a+t) (by omega) (by omega)
      (by intro z j u;rw [f.row _ j (by omega)];omega)
    have k := cutCount (P:=P) (l:=a+3) (r:=a+i) (x:=a+3) (by omega) (by omega)
      (by intro z j u;rw [f.row _ (by omega) (by omega)];omega)
    omega
  rw [Gap.add _ (j:=a+t) (by omega) (by omega)]
  have g := cutCount (P:=P) (l:=a) (r:=a+t) (x:=a+3) (by omega) (by omega)
    (by intro z j u;rw [f.row _ j (by omega)];omega)
  have k := cutCount (P:=P) (l:=a+t) (r:=a+i) (x:=a+t) (by omega) (by omega)
    (by intro z j u;rw [f.row _ (by omega) (by omega)];omega)
  omega


end
end NearPass.Apex
