import NearLineEdgeHingeExtra
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem evenBase (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (b : Stock a c e P) (p : P a)
    (cu : U a P (c-2)%2=0) (ct : above a P%2=1)
    (cw : ∀ i,c-2≤i → i≤k a c → i%2=0 → T a P i%2=1)
    (roof : ∀ z,P z → z<3*a+(c-2)) (l : 0<x) (v : x<c-2) (o : x%2=0)
    (fill : ∀ i,i≤x → P (2*a+i)) (mates : EvenMate a c x P) :
    ¬goodAt a c off P (2*a+x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (2*a+x) (a+k a c)
  have cap : ∀ z, Q z → z<2*a+k a c := by
    intro z g;have :=roof _ g.1.1;have :=g.2;unfold D at this;omega
  have same : ∀ z,a≤z → z<a+(c-2) → (Q z ↔ P z) := by
    intro z _ _;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have even (i) (hi : c-2≤i) (ui : i≤k a c) (oi : i%2=0) : T a Q i%2=0 := by
    have d : T a Q i+1=T a P i := by
      apply popDrop (by omega) (by omega) (fill _ (Nat.le_refl x))
      intro z _ _
      rw [show Q=duo a c P (2*a+x) (a+k a c) from rfl,duoBefore (by omega) (by omega)]
      exact and_congr_right (fun _=>and_iff_left (by omega))
    have :=cw i hi ui oi;omega
  have high :=b.high (a+k a c) (by omega) (by omega)
  intro attack
  apply (recursion.mp attack.2).2
  refine ⟨_,survives high (by omega) (by omega), extra s ll hl (r:=x) ?_⟩
  change Extra a c x Q
  refine ⟨duoFrame f (by omega) (by omega),cap,l,v,o,?_,?_,?_,even _ (by omega) (by omega) (by omega),?_,
    (same _ (by omega) (by omega)).mpr p,?_,sameMate mates (fun _ _ _=>same _ (by omega) (by omega)),?_⟩
  · intro i g;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (fill _ (by omega))
  · intro g;exact g.1.2 (.inl rfl)
  · unfold T;rw [Gap.add _ (j:=2*a+k a c) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (by intro z l _ p;have :=cap _ p;omega),Nat.add_zero]
    exact even _ (by omega) (by omega) (by omega)
  · have d : above a Q+1=above a P := by
      apply popDrop (by omega) (by omega) high
      intro z _ _
      rw [show Q=duo a c P (2*a+x) (a+k a c) from rfl,duoBefore (by omega) (by omega)]
      exact and_congr_right (fun _=>and_iff_right (by omega))
    omega
  · unfold U;rw [popEq same];exact cu
  intro z h u;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (b.high _ (by omega) u)

theorem evenPuncture (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : EvenPuncture a c := by
  intro P r x f l v o
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.odd;have :=f.top
  have b : Stock a c r P:=⟨f.pos,by omega,f.odd,f.row _ (by omega),f.bp,f.center,f.high⟩
  have cu : U a P (c-2)%2=0 := by
    unfold U;rw [Gap.add _ (j:=a+r) (by omega) (by omega),
      popfull (l:=a) (r:=a+r) (by intro z l h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.row _ (by omega))]
    have :=b.even s;omega
  have ct : above a P%2=1 := by
    unfold above;rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega)]
    have :=b.upper s;unfold U at cu;omega
  refine evenBase s ll hl f.toFrame b (f.row 0 (by omega)) cu ct ?_
    (fun z p=>by have :=f.bound _ p;omega) l (by omega) o (fun i h=>f.cols _ (by omega)) ?_
  · intro i w u oi
    have z : pairs P (2*a+(r+1)) (2*a+i) := fun _ l h=>f.cp _ l (by omega)
    unfold T;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      Gap.add _ (l:=2*a+r) (j:=2*a+(r+1)) (by omega) (by omega),
      pop0 (l:=2*a+r) (r:=2*a+(r+1)) (by intro z h v;rw [show z=2*a+r by omega];exact f.gap),
      popfull (l:=2*a) (r:=2*a+r) (by intro z l h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.cols _ (by omega))]
    have :=z.even (by omega);omega
  exact mate s o v f.odd (by omega) (f.row _ (by omega)) (fun _ _ _ _ _=>f.row _ (by omega)) f.bp

theorem First.evenPuncture (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : First a c h e P) (l : 0<x) (v : x<h) (o : x%2=0) : ¬goodAt a c off P (2*a+x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.odd;have :=f.stock.stop;have :=f.top
  refine evenBase s ll hl f.toFrame f.stock (f.prefixB 0 (by omega)) (f.counts s).1 (f.counts s).2 ?_
    (fun z p=>by have :=f.roof _ p;omega) l (by omega) o (fun i g=>(f.lowC _ (by omega)).mpr (by omega)) (f.mate s v o)
  intro i w u _
  unfold T;rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),
    pop0 (l:=2*a+h) (by intro z j t p;obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega);have :=(f.lowC _ (by omega)).mp p;omega),
    popfull (l:=2*a) (r:=2*a+h) (by intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact (f.lowC _ (by omega)).mpr (by omega))]
  omega

#print axioms evenPuncture
#print axioms First.evenPuncture
end
end NearPass.Hinge.Parcel
