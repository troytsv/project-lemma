import NearLineMiddleAnchorGapHandle
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Wave (a c r : Nat) (P : Board) : Prop where
  low : 3≤r
  high : r≤c-5
  odd : r%2=1
  left : pairs P (2*a+3) (2*a+r)
  gap : ¬P (2*a+r)
  right : pairs P (2*a+(r+1)) (2*a+k a c)
  zero : ¬P (2*a+k a c)
  far : pairs P (2*a+k a c+1) (3*a)

theorem Wave.rb (s : Size a c) (f : Wave a c r P) : Ribbon P (2*a+3) (2*a+k a c) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  apply Ribbon.join (i:=2*a+r) (Ribbon.block f.left (by omega)) _ (by omega) (by omega)
  apply Ribbon.join (i:=2*a+(r+1)) _ (Ribbon.block f.right (by omega)) (by omega) (by omega)
  exact Ribbon.empty (fun z l v p=>f.gap (by rwa [show 2*a+r=z by omega]))

theorem Wave.fe (s : Size a c) (f : Wave a c r P) : F a c P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  have t:=f.far.even (by omega)
  unfold F;rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),
    pop0 (fun z l v p=>f.zero (by rwa [show 2*a+k a c=z by omega]))]
  omega

theorem Wave.fs (s : Size a c) (f : Wave a c r P) (pos : 0<y) (e : V a c P y%2=1) :
    y%2=0 ∧ P (2*a+k a c+(y-1)) ∧ P (2*a+k a c+y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  unfold V at e
  by_cases d : 2*a+k a c+y≤3*a
  · have n:=f.far.even (by omega)
    rw [Gap.add _ (j:=2*a+k a c+y) (by omega) d] at n
    obtain ⟨_,_,o,b,t⟩:=arc (i:=2*a+k a c+y) (by omega) d (by omega) f.far (by omega)
    exact ⟨by omega,by rwa [show 2*a+k a c+(y-1)=2*a+k a c+y-1 by omega],t⟩
  rw [pop0 (by intros;omega)] at e;omega

theorem Wave.valid (s : Size a c) (f : Wave a c r P) (none : ∀ i,i<3 → ¬P (2*a+i))
    (eb : above a P%2=0) : Valid a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  have l : L a c P%2=0 := by
    unfold L;rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
      pop0 (by intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact none _ (by omega))]
    rw [Nat.zero_add];exact (f.rb s).even
  refine .inl ⟨eb,by rw [counts s];have := f.fe s;omega,?_⟩
  intro b g o;refine ⟨?_,fun t=>by have := t.1;omega⟩
  intro t d u h x
  have v := (f.fs s d x).1
  unfold T at h
  by_cases j : t≤3
  · rw [pop0 (by intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact none _ (by omega))] at h
    omega
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
    pop0 (by intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact none _ (by omega)),Nat.zero_add] at h
  have m : b>r := by
    have e := g.mem.2
    have w : 3≤b := Nat.le_of_not_gt (fun z=>none _ z e)
    by_cases k : b<r
    · have y := f.left (2*a+(b-1)) (by omega) (by omega) (by omega)
      rw [show 2*a+(b-1)+1=2*a+b by omega] at y
      have := g.least _ ⟨by omega,y.mpr e⟩;omega
    omega
  by_cases t' : t≤r
  · obtain ⟨_,_,_,p⟩ := (f.rb s) _ (by omega) (by omega) h
    have := g.least t ⟨by omega,p⟩;omega
  rw [Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),
    ← Nat.add_assoc,pop,ite_eq_left (show 2*a+3≤2*a+r by omega),bit0 f.gap] at h
  have a1 := f.left.even (by omega)
  have a2 := (f.right.sub (j:=2*a+t) (Nat.le_refl _) (by omega) rfl).even (by omega)
  rw [← Nat.add_assoc] at a2;omega

end
end NearPass.Anchor.Gap
