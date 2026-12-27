import NearLineEdgeHingeSpec
import NearLineMiddleAnchorPenRet
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


theorem Stock.same (s : Size a c) (v : Stock a c e P) (b : ∀ z, a+e≤z → z<2*a → (Q z ↔ P z)) :
    Stock a c e Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl;have :=v.odd;have :=v.stop
  refine ⟨v.pos,v.stop,v.odd,(b _ (by omega) (by omega)).mpr v.edge,
    v.aligned.byEq (by omega) (fun _ _ _=>b _ (by omega) (by omega)),?_,
    fun z l u=>(b z (by omega) u).mpr (v.high z l u)⟩
  rw [popEq (Q:=P) (fun _ _ _=>b _ (by omega) (by omega))]
  exact v.center

theorem Stock.even (s : Size a c) (v : Stock a c e P) : pop P (a+e) (a+(c-2))%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl;have :=v.odd;have :=v.stop
  rw [Gap.add _ (j:=a+(e+1)) (by omega) (by omega),
    popSingle (by omega) (by omega) v.edge (by intros;omega)]
  have :=v.aligned.even (by omega)
  omega

theorem Stock.upper (s : Size a c) (v : Stock a c e P) : pop P (a+(c-2)) (2*a)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl;have :=v.center
  rw [Gap.add _ (j:=a+2*(c-1)) (by omega) (by omega),popfull v.high]
  omega

theorem Stock.count (s : Size a c) (v : Stock a c e P) (_d : i≤c-2) :
    H a c P i=c-1-i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold H
  rw [popfull (fun z j u => v.high z (by omega) u)]; omega

theorem Stock.noAttack (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (z : P a) (v : Stock a c e P)
    (k' : U a P (c-2)%2=0 ∨ T a P (c-2)%2=0) : Hall.AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Hall.classify s ll hl f _ (fun _ _ => noHigh z)
  rintro i l ⟨o,_,⟨_,_,_,m,w⟩|⟨_,v',n,_⟩⟩
  · exact m.2 0 (by omega) z
  have j := v.count (i:=i) s (by omega)
  have e : i=c-2 := by omega
  subst i; omega

theorem First.bp (s : Size a c) (f : First a c h e P) : pairs P (a+1) (a+e) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl;have :=f.odd
  intro i l v o
  by_cases t : a+h≤i
  · exact f.shifted _ t v (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
  rw [Nat.add_assoc]
  exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))

theorem First.counts (s : Size a c) (f : First a c h e P) :
    U a P (c-2)%2=0 ∧ above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl;have :=f.stock.odd;have :=f.stock.stop
  have d :=oddFrom (f.prefixB 0 f.low) (by omega) (f.bp s) (by omega)
  have n:=f.stock.even s;have :=f.stock.upper s
  simp only [Nat.add_zero] at d
  unfold U
  unfold above
  rw [Gap.add _ (j:=a+(c-2)) (r:=2*a) (by omega) (by omega),
    Gap.add _ (j:=a+e) (by omega) (by omega)]
  omega

#print axioms First.counts
end
end NearPass.Hinge.Parcel
