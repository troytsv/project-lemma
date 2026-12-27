import NearLineEdgeHingeCenter
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem Second.lowOdd (s : Size a c) (f : Second a c y r b P) (ht : P (3*a-1))
    (l : y<i) (v : i≤c-2) (w : U a P i%2=1) : i%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  by_cases e : i%2=0
  · exact e
  have n := (f.alignedB s).even (by omega)
  have sp : pairs P (a+(y+1)) (a+(c-3)) := by
    intro z l h o
    by_cases k : z<a+b
    · exact f.shifted _ l k o
    exact iff_of_true (f.light.2.2 ht _ (by omega) (by omega))
      (f.light.2.2 ht _ (by omega) (by omega))
  have d : pop P (a+(y+1)) (a+i)%2=0 :=
    (sp.sub (Nat.le_refl _) (by omega) rfl).even (by omega)
  unfold U at w
  rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
    Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
    pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)] at w
  omega
theorem Second.toSep (s : Size a c) (f : Second a c y r b P) (ht : P (3*a-1))
    (l : a+(c-2)≤i) (v : i<a+k a c) (p : P i) :
    Separate a c y r (duo a c P i (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have q := f.stock.high (2*a-1) (by omega) (by omega)
  have n := (f.counts s).2
  have total : above a (duo a c P i (2*a-1))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eq : ∀ t, t≤c-2 → H a c (duo a c P i (2*a-1)) t+1=c-1-t := by
    intro t g
    rw [←f.stock.count s g]
    exact popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,f.top,f.even,f.le,f.evenR,
    by omega,fun p => f.gap p.1.1,(f.alignedB s).byEq (by omega)
      (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    fun p => p.2 (.inl rfl),⟨y,by omega,by omega,by have := eq y (by omega); omega⟩,?_⟩
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    exact iff_of_false (fun ⟨p,w,q⟩ => by have := f.roof z p; unfold D at w q; omega) (by omega)
  intro t b d o
  unfold U at o
  rw [popEq (Q:=P) (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))] at o
  have := f.lowOdd s ht b d o
  have := eq t d; omega

theorem Second.leave (s : Size a c) (f : Second a c y r b P) (ht : ¬P (3*a-1)) :
    Pen.Ret a c (r-1) (y+1) (duo a c P (2*a-1) (2*a+(r-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  let Q :=duo a c P (2*a-1) (2*a+(r-1))
  have g : ∀ i,i<k a c → (Q (2*a+i) ↔ i<r-1) := by
    intro i l;unfold Q;rw [duoBefore (by omega) (by omega),f.lowC _ l];omega
  have eq : ∀ z,2*a+k a c≤z → z<3*a → (Q z ↔ P z) := by
    intro z l h;unfold Q;rw [duoEq];apply and_iff_left_of_imp;intro p
    have d : z≠3*a-1 := fun e=>ht (e ▸ p)
    unfold D;omega
  have last:=f.stock.high (2*a-1) (by omega) (by omega)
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
  · change U a Q (y+1)%2=0
    unfold U;rw [popEq (Q:=P) (fun z l h=>duoSame (by omega) (by omega) (by omega) (by omega)),
      Gap.add _ (j:=a+y) (by omega) (by omega), pop0 (l:=a+y) (by
        intro z l u;rw [show z=a+y by omega]; exact f.gap)]
    have := (f.alignedB s).even (by omega);omega
  · have d : H a c Q (y+1)+1=H a c P (y+1) :=
      popDrop (by omega) (by omega) last (fun z l h=>by
        unfold Q;rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _=>by omega))
    rw [f.stock.count s (by omega)] at d
    change H a c Q (y+1)%2=1;omega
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
  · change far a c Q%2=0;unfold far;rw [popEq eq];exact f.evenC
  intro i _ p j q
  have := (g _ p.1).mp p.2
  have := f.highC _ q.1 q.2.1.1 _ f.top f.gap; omega

#print axioms Second.leave
end
end NearPass.Hinge.Parcel
