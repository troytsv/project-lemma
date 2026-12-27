import NearLineMiddleSwitchRailCore
import NearLineMiddleAnchorPenRet
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
theorem Flat.leave (s : Size a c) (f : Flat a c y r P) :
    Pen.Ret a c (r-1) (r+1) (duo a c P (2*a-1) (2*a+(r-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  let Q :=duo a c P (2*a-1) (2*a+(r-1))
  have g : ∀ i,i<k a c → (Q (2*a+i) ↔ i<r-1) := by
    intro i l;unfold Q;rw [duoBefore (by omega) (by omega),f.lowC _ l];omega
  have eq : ∀ z,2*a+k a c≤z → z<3*a → (Q z ↔ P z) := by
    intro z l h;unfold Q;rw [duoEq];apply and_iff_left_of_imp;intro p
    have d : z≠3*a-1 := by have := f.highC _ l h p;omega
    unfold D;omega
  have last:=f.stock.high (z:=2*a-1) s (by omega) (by omega)
  have low : ∀ z,a≤z → z<a+r → Q z := by
    intro z l h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega))
  have n : above a Q+1=above a P :=
    popDrop (by omega) (by omega) last (fun z l h=>by
      unfold Q;rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _=>by omega))
  have := (f.counts s).2
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,by omega,by omega,by omega,by change above a Q%2=1;omega,
    fun p=>p.1.2 (.inl rfl),low _ (by omega) (by omega),(g 0 (by omega)).mpr (by omega),low _ (by omega) (by omega),
    fun z l h _=>iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega)),?_,?_,?_,?_,?_⟩
  · intro z p;have :=f.roof _ p.1.1;have :=p.1.2;unfold D at this;omega
  · change U a Q (r+1)%2=0
    unfold U;rw [popEq (Q:=P) (fun z l h=>duoSame (by omega) (by omega) (by omega) (by omega)),
      Gap.add _ (j:=a+r) (by omega) (by omega), pop0 (l:=a+r) (by
        intro z l u;rw [show z=a+r by omega]; exact f.first)]
    rw [popfull (by intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.prefixB _ (by omega))];omega
  · have d : H a c Q (r+1)+1=H a c P (r+1) :=
      popDrop (by omega) (by omega) last (fun z l h=>by
        unfold Q;rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _=>by omega))
    rw [f.stock.count s (by omega)] at d
    change H a c Q (r+1)%2=1;omega
  · intro i l h o
    have n : T a Q i=min i (r-1) := by
      unfold T;rw [Gap.add _ (j:=2*a+min i (r-1)) (by omega) (by omega),
        popfull (by intro z l w;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l;exact (g _ (by omega)).mpr (by omega)),
        pop0 (l:=2*a+min i (r-1)) (by
          intro z v w p;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
          have :=(g _ (by omega)).mp p;omega)]
      omega
    change T a Q i%2=0 at o
    exact ⟨by omega,by omega,(g _ (by omega)).mpr (by omega),(g _ (by omega)).mpr (by omega),by omega,.inl (by omega)⟩
  · change far a c Q%2=0;unfold Anchor.far;rw [popEq eq];exact f.evenC
  intro i _ p j q
  have := (g _ p.1).mp p.2
  have := q.1;have := f.highC _ (by omega) (by omega) q.2.1.1; omega

#print axioms Flat.leave
end
end NearPass.Switch.Rails
