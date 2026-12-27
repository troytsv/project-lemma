import NearLineMiddleSwitchOne
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem dropLater (s : Size a c) (f : Packet a c r P) (t : r≤c-3)
    (l : 0<i) (u : i<r) (m : 3*a≤j) :
    Packet a c i (duo a c P (a+i) j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have eq : far a c (duo a c P (a+i) j)=far a c P := by
    apply popEq
    intro z v w
    rw [duoEq]; refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le v
    have := f.offset b (by omega) p
    unfold D; omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_,?_,?_,eq.symm ▸ f.evenC,?_,fun b v p => Nat.le_trans (by omega) (f.offset b v p.1.1)⟩
  · exact f.high.same (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega))
  · intro b v
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega))
  · intro b v
    rw [duoEq,f.lowC _ v]; unfold D; omega
  · intro b v p k w d
    have := f.offset b v p.1.1
    by_cases e : k≤b
    · exact e
    exact f.highC b v p.1.1 k w (fun q => d
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr q))
  intro z p
  have := p.1.2; unfold D at this; omega


theorem Trace.fill (o : Trace P l i m) (w : i≤r) (d : ∀ z,i≤z → z<r → ¬P z) :
    Trace P l r m := by
  induction r with
  | zero => rw [show 0=i by omega];exact o
  | succ r ih =>
    by_cases e : r+1=i
    · rw [e];exact o
    exact .skip (ih (by omega) (fun z b v=>d z b (by omega))) (d _ (by omega) (by omega))

theorem Dual.change (s : Size a c) (f : Dual a c y r P) (d : r=y) (a1 : t=y-2 ∨ 3≤y ∧ t=y-3)
    (b1 : Trace P (3*a) (3*a+t) 2) (b2 : ∀ z,3*a+t<z → z<3*a+r → ¬P z) :
    One a c (y-1) (duo a c P (a+(y-1)) (3*a+t)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have u := dropLater (i:=y-1) (j:=3*a+t) s f.toPacket (by omega) (by omega) (by omega) (by omega)
  refine makeOne u (by omega) (by omega) (by omega) ?_ ?_ (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))
  · intro z j v o
    by_cases b : z=a+(y-1)
    · subst z
      rw [show a+(y-1)+1=a+y by omega]
      exact iff_of_false (fun p => p.1.2 (.inl rfl)) (fun p => f.gap p.1.1)
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.shifted _ (by omega) v (by omega)

  have d : Trace (duo a c P (a+(y-1)) (3*a+t)) (3*a) (3*a+t) 3 :=
    (b1.weaken (by omega)).byEq (by
      intro z j v;rw [duoEq];apply and_iff_left;unfold D;omega)
  apply d.fill (by omega)
  intro z j v p
  exact b2 _ (by have :=p.2;unfold D at this;omega) (by omega) p.1.1

theorem Dual.shorter (s : Size a c) (f : Dual a c y r P)
    (l : 2≤i) (u : i+1<r) (v : i+1<y-1) (e : i%2=0) (w : Trace P (3*a) (3*a+i) 2) :
    Dual a c y i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have t := f.toPacket.drop (j:=a+i+1) s (by omega) (by omega) (by omega) (.inl rfl) (by omega)
  refine ⟨t.toFrame,l,by omega,f.top,f.even,e,t.high,t.prefixB,t.lowC,t.highC,t.evenC,t.roof,fun p => f.gap p.1.1,fun p => p.1.2 (.inl rfl),
    f.aligned.drop (i:=a+i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),⟨i,.inl ⟨by omega,rfl⟩,?_,by intro z j r; omega⟩,
    (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  exact w.byEq (fun z j v =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) (.inl rfl) j (by omega)).trans
      (and_iff_left (by omega)))


#print axioms Dual.change
end
end NearPass.Switch
