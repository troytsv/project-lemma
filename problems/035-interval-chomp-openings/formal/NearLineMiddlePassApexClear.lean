import NearLineMiddlePassApexThin
namespace NearPass.Apex
open Interval NearRim Band Hall Index
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Thin.clear (s : Size a c) (f : Thin a c t P) (l : a+(c-2)≤x) (h : x<2*a-1)
    (g : x=2*a-2 → t=c-3) (v : y=a+k a c ∨ y=a+(c-1))
    (w : x≠y) (b : x=a+k a c ∨ y=a+k a c) :
    Index.Quiet a c P x := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P x y
  have p := f.hit (x:=x) (by omega) (by omega) (by omega) (by omega)
  have q := f.hit (x:=y) (by omega) (by omega) (by omega) (by omega)
  have e : above a Q+2=above a P := duoCount p q w (by omega) (by omega) (by omega) (by omega)
    (by omega) c
  have := f.oddB s
  have u : U a Q (c-2)=U a P (c-2) :=
    popEq (fun _ j z=>duoSame (by omega) (by omega) (by omega) (by omega))
  have row : ∀ z, a≤z → z<2*a → z≠x → z≠y → z≠a+3 → z≠a+t → Q z := by
    intro z j d n m a b
    exact (duoSame (by omega) (by omega) n m).mpr (f.hit j d a b)
  have z : Q (2*a) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  have early : ∀ z, Q z → z≤2*a := by
    intro z u
    by_cases j : 2*a<z
    · have t := f.only _ u.1.1 j;have := u.1.2;have := u.2
      unfold D at *;omega
    omega
  have ll : Guarded.Core a c 1 Q := ⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ m=>by have := early _ m;omega,by omega,by omega,
    fun i j=>by rw [show i=0 by omega];exact z,fun m=>by have := early _ m;omega⟩
  have ec : T a Q a=1 :=
    popSingle (by omega) (by omega) z (by intro z j b p;have := early _ p;omega)
  have el : U a Q (c-2)%2=0 := by rw [u];exact f.u s
  have d : Q (2*a-1) := row _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r : Guarded.Run a c 1 Q := by
    intro i j k p first
    have := f.lo
    by_cases m : i=1
    · omega
    exact False.elim (first 1 (by omega) (by omega)
      (row _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  refine refute (y:=y) ⟨survives q (by omega) (by omega),?_⟩
  by_cases k : x=2*a-2
  · exact Anchor.Pen.gapGood s (lowLaw s) (Table.highRule s) (common s).hall (P:=Q) (r:=1)
      ⟨ll,rfl,by omega,by omega,el,d,
        row _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        fun p=>((f.row _ (by omega) (by omega)).mp p.1.1).2 (by omega),r⟩
  exact (Table.prot s).odd (P:=Q) ll.toFrame ll.bound ll.pos ll.le rfl ll.before ll.absent
    (by omega) (by omega) el d
    (row _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) r

theorem Thin.works (s : Size a c) (f : Thin a c t P) : Loss a c off P := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  induction eq : Interval.count P (3*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    apply recursion.mpr
    refine ⟨fun h=>h,?_⟩
    rintro ⟨x,p,h⟩
    by_cases r : x<a
    · exact (f.twin s).free s x r ⟨p,h⟩
    by_cases z : x=a
    · subst x;exact (f.twin s).atZero s ⟨p,h⟩
    by_cases j : x<a+(c-2)
    · exact f.low s (by omega) j ⟨p,h⟩
    by_cases b : x<2*a-1
    · by_cases e : x=2*a-2 ∧ t≠c-3
      · exact f.pen s e.2 (e.1 ▸ show goodAt a c off P x from ⟨p,h⟩)
      by_cases m : x=a+k a c
      · exact f.clear s (by omega) b (by omega) (.inr rfl) (by omega) (.inl m) ⟨p,h⟩
      exact f.clear s (by omega) b (by omega) (.inl rfl) m (.inr rfl) ⟨p,h⟩
    by_cases l : x=2*a-1
    · subst x;exact f.last s ⟨p,h⟩
    by_cases l : x=2*a
    · subst x;exact f.center s ⟨p,h⟩
    have g := f.only _ p (by omega)
    obtain ⟨y,j,r,q,n⟩ := popOther (by omega) g.2.2 p f.even
    have u : cut a c P x y := survives q n (by omega)
    have v := dropSize a c p _ g.2.2
    have m := dropSize a c u _ r
    apply done u _ h
    apply ih _ (by omega) _ rfl
    change Thin a c t (duo a c P x y)
    refine ⟨duoFrame f.toFrame (by omega) (by omega),f.lo,f.ne,f.hi,?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
      fun _ w d=>f.only _ w.1.1 d,?_⟩
    · intro z w t;rw [duoSame (by omega) (by omega) (by omega) (by omega),f.row _ w t]
    have cnt : F a c (duo a c P x y)+2=F a c P :=
      duoCount p q n.symm (by omega) g.2.2 j r (by omega) c
    have := f.even
    omega

#print axioms Thin.works

end
end NearPass.Apex
