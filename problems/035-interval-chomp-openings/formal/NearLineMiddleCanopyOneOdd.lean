import NearLineMiddlePassIndexCover
import NearLineMiddleProtectedHingeNeutral
import NearLineMiddleAnchorPenActive
import NearLineMiddlePassTableB
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure Sparse (a c t : Nat) (P : Board) : Prop extends Frame a c P where
  low : 3≤t
  hi : t<c-2
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+1 ∧ z≠a+t)
  origin : P (2*a)
  gap : ∀ z,P z → 2*a<z → 2*a+k a c≤z
  roof : ∀ z,P z → z<3*a-1
  par : F a c P%2=1

theorem Sparse.eb (s : Size a c) (h : Sparse a c t P) : above a P%2=1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  have x : pop P a (a+t)+1=a+t-a :=
    Spine.missingCount (i:=a+1) (by omega) (by omega)
      (by intro z l d;rw [h.row _ l (by omega)];omega)
  have y : pop P (a+t) (2*a)+1=2*a-(a+t) :=
    Spine.missingCount (i:=a+t) (by omega) (by omega)
      (by intro z l d;rw [h.row _ (by omega) d];omega)
  unfold above;rw [Gap.add _ (j:=a+t) (by omega) (by omega)];omega

theorem Sparse.count (s : Size a c) (h : Sparse a c t P) : U a P (c-2)%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  have x : above a P%2=1 := h.eb s
  unfold above at x
  rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),
      popfull (l:=a+(c-2)) (by intro z b d;rw [h.row _ (by omega) d];omega)] at x
  unfold U;omega

theorem Sparse.tail (s : Size a c) (h : Sparse a c t P) (_l : i<c-1) :
    H a c P i=c-1-i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  unfold H;rw [popfull (by intro z b d;rw [h.row _ (by omega) d];omega)];omega

theorem Sparse.zero (s : Size a c) (h : Sparse a c t P) : P a := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  rw [h.row _ (by omega) (by omega)];omega

theorem Sparse.free (s : Size a c) (h : Sparse a c t P) : AFree a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  apply classify s (lowLaw s) (Table.highRule s) h.toFrame _ (fun _ _ => noHigh (h.zero s))
  rintro i d ⟨n,_,⟨_,_,_,m,_⟩|⟨_,_,f,_⟩⟩
  · exact m.2 0 (by omega) (h.zero s)
  have :=h.count s;rw [h.tail s d] at f
  rw [show i=c-2 by omega] at n;omega

theorem Sparse.c0 (s : Size a c) (h : Sparse a c t P) : won a c (cut a c P (2*a)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  have b : above a (cut a c P (2*a))=above a P :=cPop (by omega) (by omega)
  have n :=h.eb s
  intro d
  rcases (Table.double s ⟨h.toFrame.keep (by omega),fun _ p => by have :=h.roof _ p.1;omega,
    survives (h.zero s) (by omega) (by omega),fun p =>p.2 (.inl rfl)⟩).mp d with u|⟨_,_,_,_,i,f,_⟩
  · have :=u.evenB;omega
  have :=f.mem.2.2;unfold D at this
  have :=f.mem.1;have :=h.gap _ f.mem.2.1 (by omega);omega

#print axioms Sparse.free

end
end NearPass.Index.Single
