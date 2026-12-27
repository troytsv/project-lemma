import NearLineMiddleAnchorGapArchEven
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Arching.finalFar (s : Size a c) (pl : ProtectedLaw a c) (f : Arching a c h y t P)
    (l : 2*a+k a c≤z) (_p : P z)
    (last : ∀ x,2*a+k a c≤x → P x → x=z) :
    Loss a c off (duo a c P z (a+(h-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P z (a+(h-1))
  have roof : ∀ i,Q i → i<2*a+(h-1) := by
    intro i q
    by_cases d : 2*a+k a c≤i
    · exact False.elim (q.1.2 (.inl (last i d q.1.1).symm))
    have w:=q.2;unfold D at w;omega
  have cp : ∀ i,i<2*a+(h-1) → i≠a+(h-1) → (Q i ↔ P i) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have g : pairs Q (2*a) (2*a+(h-1)) :=
    (wholeRow f.c0 f.c1 f.cp).byEq (by omega) (fun _ _ _=>cp _ (by omega) (by omega))
  obtain ⟨r,b,v,o,mem,n⟩:=firstRowGap ((cp _ (by omega) (by omega)).mpr f.c0)
    (b:=h-1) (fun p=>by have := roof _ p;omega) (by omega) g
  apply pl.even (P:=Q) (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun i p=>by have := roof _ p;omega) b (by omega) o mem n _ _
    (fun p=>False.elim (f.last p.1.1)) (f.mate s o (fun _ _ _=>cp _ (by omega) (by omega)))
  · unfold T;rw [Gap.add _ (j:=2*a+(h-1)) (by omega) (by omega),
      pop0 (l:=2*a+(h-1)) (fun i d _ p=>by have := roof _ p;omega)]
    have := g.even (by omega);omega
  · unfold Q
    have q : cut a c P z (a+(h-1)) := survives (f.prefixB _ (by omega)) (by omega) (by omega)
    have n : above a (duo a c P z (a+(h-1)))+1=above a (cut a c P z) :=
      dPop (by omega) (by omega) (by omega) q
    have m : above a (cut a c P z)=above a P := cPop (by omega) (by omega)
    omega

theorem arch (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (_hh : HallLaw a c)
    (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Arching a c h y t P) :
    Loss a c off P := by
  apply solve (Arching a c h y t) _ f
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  refine ⟨fun z p=>by have := f.roof s z p;omega,LowC.aQuiet s ll hl f.toFrame (f.prefixB 0 (by omega))
    (fun _ _ _ p=>False.elim (f.last p)),?_⟩
  intro z l p
  have := f.roof s z p
  by_cases r : z<2*a
  · by_cases g : z=a
    · subst z;exact .inl (f.atZero s ll)
    by_cases g : z=a+1
    · subst z;exact .inl (f.atOne s ol)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact .inl (f.tailB s tl ol (by omega) (by omega) p)
  by_cases d : 2*a+k a c≤z
  · by_cases last : ∀ x,2*a+k a c≤x → Q x → x=z
    · exact .inl (done (survives (f.prefixB (h-1) (by omega)) (by omega) (by omega))
        (f.finalFar s pl d p last))
    obtain ⟨x,u,q,n⟩ : ∃ x,2*a+k a c≤x ∧ Q x ∧ x≠z := by
      apply Classical.byContradiction;intro w
      exact last (fun x u q=>Classical.byContradiction (fun n=>w ⟨x,u,q,n⟩))
    have := f.roof s x q
    exact again p q n.symm (by omega) (by omega) (.inl rfl) (f.keepPair s p q n.symm (.inr ⟨d,u⟩))
  have m : z<2*a+h := by
    apply Classical.byContradiction;intro w;exact f.near _ (by omega) (by omega) p
  by_cases g : z=2*a
  · subst z;have v:=(f.start s tl).1;exact .inl (done v.1 v.2)
  by_cases g : z=2*a+1
  · subst z;have v:=(f.start s tl).2;exact .inl (done v.1 v.2)
  by_cases w : z%2=0
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact .inl (f.evenC s pl (by omega) (by omega) (by omega) p)
  obtain ⟨i,d,u,e,q,t,n⟩:=f.cp.mate p (by omega) (by omega) (by omega)
  exact again q t (by omega) (by omega) (by omega) n
    (f.keepPair s q t (by omega) (.inl ⟨d,u,by omega,rfl⟩))

theorem archLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (_sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) 
    (_ext : ExtendedELaw a c) : Switch.ArchLaw a c :=
  fun {_ _ _ _} f=>arch s ll hl hh pl tl ol (toArching s f)

#print axioms archLaw
#print axioms arch

end
end NearPass.Anchor.Gap
