import NearLineMiddleProtectedHingeBurst
import NearLineMiddleHingeOddOpen
import NearLineMiddlePassOrigin
import NearLineMiddleProtectedTwoClose
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar Two

theorem enterLast (s : Size a c) (h : Split a c r P) (l : 2≤t) (v : t<r) (e : t%2=0)
    (d : Anchor.far a c (cut a c P (a+t))%2=0)
    (last : P (3*a-1)) (gap : ∃ i,i<c-2 ∧ ¬P (a+i)) :
    ∃ u,Rack a c t u (duo a c P (a+t) (2*a-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  obtain ⟨u,b,z,o,m,f⟩:=firstGap s h gap
  let Q:=duo a c P (a+t) (2*a-1)
  have r' : P (2*a-1) :=h.high _ (by omega) (by omega)
  have eb : above a Q + 2=above a P :=
    duoCount (h.row _ (by omega : t≤r)) r' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
  have g (i) (b : i<t) : Q (2*a+i) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.cols _ (by omega))
  have front (i) (b : i≤u) : Q (a+i) ↔ i≠t ∧ i≠u := by
    unfold Q;rw [duoBefore (by omega) (by omega),f i b];omega
  have ro (z) (p : Q z) : z<3*a := by
    have := h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have far : F a c Q+1=Anchor.far a c (cut a c P (a+t)) := by
    have q : cut a c P (a+t) (3*a-1) := ⟨last,by unfold D;omega⟩
    apply popDrop (by omega) (by omega) q
    intro i b t;unfold Q duo cut;apply and_congr_right;intro;unfold D;omega
  refine ⟨u,⟨duoFrame h.toFrame (by omega) (by omega),l,e,by omega,z,o,ro,
    show above a Q%2=1 by have :=rowOdd s h;omega,front,?_,g 0 (by omega),g _ (by omega),?_,?_,?_,
    show F a c Q%2=1 by omega⟩⟩
  · intro i b j;rw [duoBefore (by omega) (by omega),and_iff_right (h.high _ (by omega) (by omega))];omega
  · intro i j y _
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    exact iff_of_true (g i (by omega)) (by rw [Nat.add_assoc];exact g _ (by omega))
  · intro i d;have := d.1;have :=d.2.1.2;unfold D at this;omega
  intro i q
  have :=q.1
  by_cases e : u<i
  · exact e
  exact (m (Hall.forced s h.toFrame q.2.1.1 (by omega) (by omega) (by omega) (by omega))).elim


theorem Split.burst (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (bl : FinalBurstLaw a c)
    (h : Split a c r P) (g : Neutral a c P) (l : 2≤t) (v : t<r) (e : t%2=0)
    (d : Anchor.far a c (cut a c P (a+t))%2=0) : ¬goodAt a c off P (a+t) := by
  have :=s.width;have :=s.offset;have :=h.top
  by_cases p : P (3*a-1)
  · by_cases full : ∀ i,i<c-2 → P (a+i)
    · exact bl h g l v e d (.inr full)
    have gap : ∃ i,i<c-2 ∧ ¬P (a+i) := by
      apply Classical.byContradiction;intro q
      exact full (fun i j=>Classical.byContradiction (fun n=>q ⟨i,j,n⟩))
    obtain ⟨_,q⟩:=enterLast s h l v e d p gap
    intro w
    exact done (survives (h.high (2*a-1) (by omega) (by omega)) (by omega) (by omega))
      (OddFar.rack s ll hl (twoRowsLaw s ll hl) (originLaw s ll hl) q) w.2
  exact bl h g l v e d (.inl p)

#print axioms Split.burst
end
end NearPass.Hinge
