import NearLineMiddleHingeOddOpen
import NearLineMiddleProtectedHingePlainSpec
import NearLineMiddlePassOrigin
import NearLineMiddleProtectedTwoClose
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem shiftedEven (s : Size a c) (h : Shifted a c P) :
    F a c P%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.block.even (by omega)
  unfold F
  rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),
    pop0 (r:=2*a+k a c+1) (by
      intro z l d;rw [show z=2*a+k a c by omega];exact h.zero),
    Gap.add _ (j:=3*a-4) (by omega) (by omega),
    Gap.add _ (l:=3*a-4) (j:=3*a-2) (by omega) (by omega),
    pop0 (l:=3*a-4) (by
      intro z l d;rcases (by omega : z=3*a-4 ∨ z=3*a-3) with rfl|rfl
      · exact h.empty
      exact h.next)]
  have b : pairs P (3*a-2) (3*a) := by
    intro i b v e
    rw [show i=3*a-2 by omega,show 3*a-2+1=3*a-1 by omega]
    exact h.last
  have :=b.even (by omega);omega

theorem farEven (s : Size a c) (h : Split a c r P) : F a c P%2=0 := by
  rcases h.style with d|q|q
  · unfold F;rw [pop0 d]
  · exact shiftedEven s q
  exact q.even

theorem farZero (s : Size a c) (h : Split a c r P) : ¬P (2*a+k a c) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  rcases h.style with d|q|q
  · exact d _ (by omega) (by omega)
  · exact q.zero
  obtain ⟨i,l,f⟩:=q.absent
  have v : r<i := Nat.lt_of_not_ge (fun e =>f (h.row _ e))
  exact fun p => f (Hall.forced s h.toFrame p (by omega) (by omega) (by omega) (by omega))

theorem nearOdd (s : Size a c) (h : Split a c r P) (l : r<i) (d : i≤k a c) (e : i%2=0) :
    T a P i%2=1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have v := (h.cp.sub (i:=2*a+(r+1)) (j:=2*a+i) (by omega) (by omega) rfl).even (by omega)
  unfold T
  rw [Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),
    Gap.add _ (r:=2*a+(r+1)) (j:=2*a+r) (by omega) (by omega),
    pop0 (l:=2*a+r) (by intro z b y;rw [show z=2*a+r by omega];exact h.gap),
    popfull (r:=2*a+r) (by
      intro z b y;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
      exact h.cols _ (by omega))]
  omega

theorem bEven (s : Size a c) (h : Split a c r P) :
    U a P (c-2)%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have :=h.bp.even (by omega)
  unfold U
  rw [Gap.add _ (j:=a+(r+1)) (by omega) (by omega),
    popfull (r:=a+(r+1)) (by
      intro z b y;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
      exact h.row _ (by omega))]
  omega

theorem farCut (s : Size a c) (h : Split a c r P) (l : k a c≤i) (d : i<a)
    : L a c (cut a c P (a+i))%2=1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have same : L a c (cut a c P (a+i))=T a P (k a c) := cPop (by omega) (by omega)
  rw [same];exact nearOdd s h (by omega) (by omega) (by omega)

#print axioms farEven

end
end NearPass.Hinge.OddFar
