import NearLineMiddlePassThirdHigh
namespace NearPass.Index
open Interval NearRim Band Hall Apex
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Three.lastB (s : Size a c) (f : Three a c P) : Index.Quiet a c P (2*a-1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (2*a+2)
  have w : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+3 ∧ z≠2*a-1) := by
    intro z j t
    unfold Q;rw [duoBefore (by omega) (by omega),f.row _ j t];omega
  have q : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ P z ∧ z≠3*a-1) := by
    intro z j t;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have h : F a c Q+1=F a c P := popDrop (by omega) (by omega) f.last q
  have m : F a c P%2=1 := f.odd
  have t := cutCount (P:=Q) (l:=a) (r:=2*a-1) (x:=a+3) (by omega) (by omega)
    (by intro z j t;rw [w _ j (by omega)];omega)
  have b : above a Q%2=1 := by
    unfold above
    rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
      pop0 (l:=2*a-1) (by intro z j t p;have := (w _ (by omega) t).mp p;omega)]
    omega
  refine refute (y:=2*a+2) ⟨survives f.two (by omega) (by omega),?_⟩
  apply Origin.origin s (lowLaw s) (Table.highRule s) (P:=Q)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),
    (w _ (by omega) (by omega)).mpr (by omega),
    fun p=>p.1.2 (.inl rfl),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero,
    fun _ p=>f.bound s _ p.1.1,?_⟩,b,.inl ⟨by omega,1,5,by omega,by omega,
    ⟨by omega,(w _ (by omega) (by omega)).mpr (by omega),fun _ j t=>by omega⟩,rfl,?_,?_⟩⟩
  · intro z p j;have := f.fieldC _ (by omega) p.1.1;have := p.2;unfold D at this;omega
  · have cnt:=cutCount (P:=Q) (l:=a) (r:=a+5) (x:=a+3) (by omega) (by omega)
      (by intro z j t;rw [w _ j (by omega)];omega)
    unfold U;omega
  have cnt:=cutCount (P:=Q) (l:=a+k a c+5) (r:=2*a) (x:=2*a-1) (by omega) (by omega)
    (by intro z j t;rw [w _ (by omega) t];omega)
  unfold H;omega

theorem thirdLaw (s : Size a c) : ThirdLaw a c := by
  intro P f
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  apply recursion.mpr
  refine ⟨fun h=>h,?_⟩
  rintro ⟨x,p,h⟩
  by_cases l : x<a
  · exact (f.twin s).free s x l ⟨p,h⟩
  by_cases j : 2*a≤x
  · rcases f.fieldC _ j p with rfl|rfl|w
    · exact f.center s ⟨p,h⟩
    · exact f.dropTwo s ⟨p,h⟩
    exact refute (f.matchTwo s (by omega) p).2 ⟨p,h⟩
  by_cases z : x=a
  · subst x;exact (f.twin s).atZero s ⟨p,h⟩
  by_cases v : x=a+1
  · subst x;exact f.toEdge s ⟨p,h⟩
  by_cases y : x=a+2
  · subst x;exact refute (f.matchTwo s (by omega) f.last).1 ⟨p,h⟩
  by_cases d : x=2*a-1
  · subst x;exact f.lastB s ⟨p,h⟩
  have := (f.row _ (by omega) (by omega)).mp p
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show a≤x by omega)
  by_cases b : t<c-2
  · by_cases r : F a c (cut a c P (a+t))%2=0
    · exact f.lowEven s (by omega) b r ⟨p,h⟩
    exact refute (f.oddTail s (t:=t) (by omega) (by omega) (by omega)).1 ⟨p,h⟩
  by_cases e : t<k a c+2
  · exact f.short s (by omega) (by omega) (.inl ⟨e,rfl,rfl⟩) ⟨p,h⟩
  exact f.short s (by omega) (by omega) (.inr ⟨by omega,rfl,rfl⟩) ⟨p,h⟩

#print axioms thirdLaw

end
end NearPass.Index
