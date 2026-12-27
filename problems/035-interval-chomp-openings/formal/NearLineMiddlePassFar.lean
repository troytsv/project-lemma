import NearLineMiddlePassOriginSpec
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem evenFree (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (g : Far a c P) (m : MinB a P b) (e : b%2=0) :
    AFree a c P := by
  have := s.width; have := s.offset
  have no : ∀ i, MinB a P i → i%2=1 → False := by
    intro i n o
    by_cases t : i<b
    · exact m.2 i t n.1
    exact n.2 b (by omega) m.1
  apply classify s ll hl f
  · rintro _ _ ⟨_,_,⟨_,i,_,n,o⟩|⟨v,_⟩⟩
    · exact no i n o
    have := g _ v (by omega)
    unfold k at this; omega
  intro _ _ v
  obtain ⟨i,_,n,o,_⟩ := v.minOdd
  exact no i n o

theorem farStep (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (g : Far a c P) (u : AFree a c P)
    (l : 2*a+k a c≤x) (r : x<3*a) (p : P x) :
    AFree a c (cut a c P x) := by
  have := s.width; have := s.offset
  have le : c-1<k a c := by unfold k; omega
  apply classify s ll hl (f.keep (by omega))
  · rintro i n ⟨v,w,⟨_,j,t,m,o⟩|⟨z,_⟩⟩
    · have eq : U a (cut a c P x) i=U a P i := cPop (by omega) (by omega)
      have eq' : H a c (cut a c P x) i=H a c P i := cPop (by omega) (by omega)
      have m' : MinB a P j :=
        ⟨m.1.1,fun _ a' b' => m.2 _ a' (survives b' (by omega) (by omega))⟩
      exact u i (by omega) ((ll _ f _ n).mpr ⟨by omega,by omega,.inl ⟨pop0
        (by intro y a' b' c'; have := g y c' a'; omega), j,t,m',o⟩⟩)
    have := g _ z.1 (by omega); omega
  intro _ _ v
  exact v.middle _ (Nat.le_refl _) (by unfold d; omega)
    (survives (farForced s f p l r).1 (by omega) (by omega))

theorem farLoss (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (r : ∀ z, P z → z<3*a) (g : Far a c P)
    (e : above a P%2=0) (w : F a c P%2=0) (u : AFree a c P) : Loss a c off P := by
  have := s.width; have := s.offset
  induction n : F a c P using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    apply recursion.mpr
    refine ⟨fun h => h,?_⟩
    rintro ⟨x,p,q⟩
    by_cases d : x<a
    · exact u x d ⟨p,q⟩
    by_cases t : x<2*a
    · have cnt : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) t p
      exact farOdd s ll hl (f.keep (by omega)) (by omega)
        (fun _ v => r _ v.1) (fun _ v => g _ v.1) q
    have l := g _ p (by omega)
    obtain ⟨y,h,j,b,m⟩ := popOther l (r _ p) p w
    have v := survives (x:=x) (c:=c) (a:=a) b m (by omega)
    have v₁ : F a c (cut a c P x)+1=F a c P := dPop (by omega) l (r _ p) p
    have v₂ : F a c (duo a c P x y)+1=F a c (cut a c P x) := dPop (by omega) h j v
    have v₃ : above a (duo a c P x y)=above a P :=
      Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
    exact done v (ih (F a c (duo a c P x y)) (by omega) ((f.keep (by omega : a≤x)).keep (by omega : a≤y))
      (fun _ z => r _ z.1.1) (fun _ z => g _ z.1.1)
      (show above a (duo a c P x y)%2=0 by omega) (show F a c (duo a c P x y)%2=0 by omega)
      (farStep s ll hl (f.keep (by omega)) (fun _ z => g _ z.1)
        (farStep s ll hl f g u l (r _ p) p) h j v) rfl) q

#print axioms farLoss

end
end NearPass.Origin
