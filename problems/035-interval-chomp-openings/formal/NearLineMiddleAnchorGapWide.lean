import NearLineMiddleAnchorGapWideLast
import NearLineMiddleProtectedExtSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem hot (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Hot a c h y t P) :
    Loss a c off P := by
  apply solve (Hot a c h y t) _ f
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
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
        (cool s ll hl hh pl tl ol (f.finalFar s d p last)))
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

theorem wideLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (_sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) 
    (_ext : ExtendedELaw a c) : Switch.WideLaw a c :=
  fun {_ _ _ _} f=>hot s ll hl hh pl tl ol (toHot s f)

#print axioms wideLaw
#print axioms hot

end
end NearPass.Anchor.Gap
