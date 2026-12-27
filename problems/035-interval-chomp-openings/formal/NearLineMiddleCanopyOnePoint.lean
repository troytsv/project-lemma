import NearLineMiddleCanopyOneLow
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

/-- After the two cuts at the end and the cut at B_c, the low C pair
    occupies c−3 and c−1, with the intervening cell absent. -/
structure Point (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+c ∧ z≠2*a-3 ∧ z≠2*a-2)
  col : ∀ z,2*a≤z → (P z ↔ z<2*a+c ∧ z≠2*a+1 ∧ z≠2*a+(c-2))

theorem Point.early (s : Size a c) (h : Point a c P) (d : i≤c-2) : U a P i=i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  unfold U;rw [popfull (by intro z l b;rw [h.row z l (by omega)];omega)];omega

theorem Point.last (s : Size a c) (h : Point a c P) : P (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  rw [h.row _ (by omega) (by omega)];omega

theorem Point.back (s : Size a c) (h : Point a c P) (l : i≤c-4) : H a c P i+2=c-1-i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  unfold H
  rw [NearRim.popAdd _ (j:=2*a-3) (by omega) (by omega),
    popfull (r:=2*a-3) (by intro z b d;rw [h.row _ (by omega) (by omega)];omega),
    popSingle (l:=2*a-3) (by omega) (by omega) (h.last s)
      (by intro z b d p;have :=(h.row _ (by omega) d).mp p;omega)]
  omega

theorem Point.eb (s : Size a c) (h : Point a c P) : above a P%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have z:pop P a (2*a-3)+1=2*a-3-a := Spine.missingCount (i:=a+c) (by omega) (by omega)
    (by intro z b d;rw [h.row _ b (by omega)];omega)
  unfold above
  rw [NearRim.popAdd _ (j:=2*a-3) (by omega) (by omega),
    popSingle (l:=2*a-3) (by omega) (by omega) (h.last s)
      (by intro z b d p;have :=(h.row _ (by omega) d).mp p;omega)]
  omega

theorem Point.low (s : Size a c) (h : Point a c P) (l : 2≤i) (d : i≤c-2) :
    T a P i+1=i := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have z:pop P (2*a) (2*a+i)+1=2*a+i-2*a :=
    Spine.missingCount (i:=2*a+1) (by omega) (by omega)
      (by intro z b u;rw [h.col _ b];omega)
  unfold T;omega

theorem Point.ec (s : Size a c) (h : Point a c P) : T a P a%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have t:=h.low s (i:=c-2) (by omega) (by omega)
  unfold T at *
  rw [NearRim.popAdd _ (j:=2*a+(c-2)) (by omega) (by omega),
    popSingle (l:=2*a+(c-2)) (x:=2*a+(c-1)) (by omega) (by omega)
      (by rw [h.col _ (by omega)];omega)
      (by intro z b d p;have :=(h.col _ (by omega)).mp p;omega)]
  omega

theorem Point.aQuiet (s : Size a c) (h : Point a c P) : AFree a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) h.toFrame
    ((h.row _ (by omega) (by omega)).mpr (by omega))
  intro i d n _
  by_cases v : i≤c-4
  · have :=h.back s v;left;rw [h.early s (by omega)];omega
  by_cases v : i=c-3
  · right;have :=h.low s (i:=i) (by omega) (by omega);omega
  left;rw [h.early s (by omega)];omega

#print axioms Point.aQuiet

end
end NearPass.Index.Single
