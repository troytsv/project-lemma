import NearLineMiddleAnchorGapWideEntry
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hot.fill (s : Size a c) (f : Hot a c h y t P)
    (w : ∀ z,a+2≤z → z<a+(y-2) → (Q z ↔ P z ∧ z≠a+(h-1))) :
    pairs Q (a+2) (a+(y-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  intro z l u e
  rw [w _ l u,w _ (by omega) (by omega)]
  by_cases n : z=a+(h-1)
  · rw [show z+1=a+h by omega]
    exact iff_of_false (fun p=>p.2 n) (fun p=>f.first p.1)
  rw [and_iff_left n,and_iff_left (by omega)]
  by_cases k : z<a+(h-1)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]
    exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))
  exact f.mid _ (by omega) u (by omega)

theorem Hot.atZero (s : Size a c) (ll : LowLaw a c) (f : Hot a c h y t P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  apply oddZero s ll f.toFrame (f.prefixB 0 (by omega)) (t:=2) (by omega) (by omega) _ f.high
    ⟨1,by omega,⟨survives (f.prefixB 1 (by omega)) (by omega) (by omega),
    fun i m p=>p.2 (.inl (by omega))⟩,rfl⟩
  unfold U
  rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.prefixB _ (by omega))]
  omega

theorem Hot.atOne (s : Size a c) (ol : OriginLaw a c) (f : Hot a c h y t P) :
    won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (a+1) (a+(h-1))
  have n : P (a+(h-1)) := f.prefixB _ (by omega)
  have d : cut a c P (a+1) (a+(h-1)) := survives n (by omega) (by omega)
  have b0 : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega))
  have yy : cut a c Q a (a+(y-2)) := survives ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1)
    (by omega) (by omega)
  have m : pairs (cut a c Q a) (a+2) (a+(y-2)) := by
    apply f.fill s
    intro z l u
    unfold Q duo cut
    apply Iff.intro
    · intro p;exact ⟨p.1.1.1,fun e=>p.1.2 (.inl e.symm)⟩
    rintro ⟨p,n⟩;exact ⟨⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
  obtain ⟨b,bm,e⟩:=pairStart s (by omega) (by omega) (by omega) yy m
    (fun p=>p.2 (.inl rfl)) (fun p=>p.1.1.2 (.inl rfl))
  apply done d
  apply ol.odd (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),b0,
    fun p=>f.last p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
    fun z p=>f.roof s z p.1.1,fun z p _=>by have w:=p.1.2;unfold D at w;omega⟩ _ _ bm e
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) (f.prefixB 1 (by omega)) n (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;unfold Q;omega
  unfold F
  rw [popEq (Q:=P) (fun z l u=>by
    rw [show Q=duo a c P (a+1) (a+(h-1)) by rfl,duoEq]
    exact ⟨And.left,fun p=>by have := f.far z l p;exact ⟨p,by unfold D;omega⟩⟩)]
  exact f.count
end
end NearPass.Anchor.Gap
