import NearLineMiddleProtectedHingeSplitSpec
import NearLineMiddleAnchorPenRet
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


structure Rack (a c t u : Nat) (P : Board) : Prop extends Frame a c P where
  low : 2≤t
  even : t%2=0
  smaller : t+2≤u
  hi : u<c-2
  aligned : u%2=0
  roof : ∀ z, P z → z<3*a
  eb : above a P%2=1
  front : ∀ i, i≤u → (P (a+i) ↔ i≠t ∧ i≠u)
  back : ∀ i, k a c≤i → i<a → (P (a+i) ↔ i≠a-1)
  origin : P (2*a)
  edge : P (2*a+(t-1))
  shift : pairs P (2*a+1) (2*a+(t-1))
  small : ∀ i, Left a c P i → i<t
  big : ∀ i, Right a c P i → u<i
  farOdd : F a c P%2=1

theorem Rack.last (s : Size a c) (h : Rack a c t u P) : ¬P (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  rw [show 2*a-1=a+(a-1) by omega,h.back _ (by omega) (by omega)]
  omega

theorem Rack.zero (h : Rack a c t u P) : P a :=
  (h.front 0 (by omega)).mpr (by have :=h.low;have :=h.smaller;omega)

theorem Rack.lowCount (s : Size a c) (h : Rack a c t u P) (b : t<i) (d : i≤u) :
    U a P i+1=i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have p := popDrop (P:=fun _=>True) (Q:=P) (l:=a) (r:=a+i) (x:=a+t) (by omega) (by omega)
    trivial (by
      intro z l r
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [h.front _ (by omega),true_and];omega)
  rw [popfull (fun _ _ _ => trivial)] at p
  unfold U;omega

theorem Rack.highCount (s : Size a c) (h : Rack a c t u P) (d : i≤u+1) :
    H a c P i+1=c-1-i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have p := popDrop (P:=fun _=>True) (Q:=P) (l:=a+k a c+i) (r:=2*a) (x:=2*a-1)
    (by omega) (by omega) trivial (by
      intro z l r
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [h.back _ (by omega) (by omega),true_and];omega)
  rw [popfull (fun _ _ _ => trivial)] at p
  unfold H;omega

theorem Rack.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (h : Rack a c t u P) :
    Hall.AFree a c P := by
  apply Hall.classify s ll hl h.toFrame _ (fun _ _ => noHigh h.zero)
  rintro i _ ⟨_,_,⟨_,_,_,m,_⟩|⟨_,_,_,l⟩⟩
  · exact m.2 0 (by omega) h.zero
  exact h.last s l

theorem Rack.atZero (s : Size a c) (ll : LowLaw a c) (h : Rack a c t u P) :
    won a c (cut a c P a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have := h.lowCount s (i:=t+1) (by omega) (by omega)
  have := h.highCount s (i:=t+1) (by omega)
  refine oddZero s ll h.toFrame h.zero (t:=t+1) (by omega) (by omega) (by omega) (by omega)
    ⟨1,by omega,⟨survives ((h.front _ (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩,rfl⟩
  intro v l d;have :=d.2;unfold D at this;omega

theorem Rack.strict (h : Rack a c t u P) (i) (_ : 0<i) (p : Left a c P i)
    (j) (q : Right a c P j) : i<j := by
  have :=h.small _ p;have :=h.big _ q;have :=h.smaller;omega

#print axioms Rack.atZero

end
end NearPass.Hinge.OddFar
