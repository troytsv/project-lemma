import NearLineMiddlePassIndexBit
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Scar.endFew (s : Size a c) (f : Scar a c (a-4) P)
    (n : ¬P (3*a-2)) (u : ¬P (3*a-3)) :
    goodAt a c off (cut a c P (2*a-1)) (2*a+(k a c-1)) := by
  have := s.width;have := s.offset
  have kk : k a c=a+1-c := rfl
  refine ⟨survives (f.fullC _ (by omega) (by omega) |>.mpr (by omega)) (by omega) (by omega),?_⟩
  apply Table.ex2 s (h:=a-4) (i:=k a c-1) (duoFrame f.toFrame (by omega) (by omega)) _ _ (.inr rfl) (.inr rfl)
  · intro j l t;change duo a c P _ _ j ↔ _
    rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ l t)];omega
  intro z l;change duo a c P _ _ z ↔ _
  rw [duoEq];unfold D
  constructor
  · rintro ⟨p,t⟩
    have : z≠3*a-2 := fun e=>n (e ▸ p)
    have : z≠3*a-3 := fun e=>u (e ▸ p)
    have := (f.fullC _ l (by omega)).mp p;omega
  intro t;exact ⟨(f.fullC _ l (by omega)).mpr (by omega),by omega⟩

theorem Scar.bOne (s : Size a c) (f : Scar a c i P) (h : k a c<i)
    (u : P (3*a-3)) (v : ¬P (3*a-2)) : goodAt a c off (cut a c P (2*a-1)) (a+1) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.hi
  have kk : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (a+1)
  have b : ∀ z, a≤z → z<2*a → (Q z ↔ z≠2*a-1 ∧ z≠a+1) := by
    intro z j t;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ j t)]
  have w : ∀ z, 2*a≤z → (Q z ↔ z=2*a ∨ 2*a+k a c+1≤z ∧ z<3*a-2 ∧ z≠2*a+i) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    by_cases g : z<3*a-3
    · rw [f.fullC _ j g];omega
    by_cases d : z=3*a-3
    · subst z;rw [and_iff_right u];omega
    exact ⟨fun y=>by have : z≠3*a-2 := fun t=>v (t ▸ y.1);omega,by omega⟩
  have y : above a Q+2=above a P :=
    duoCount (a:=a) (f.fullB _ (by omega) (by omega)) (f.fullB _ (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := show above a P=2*a-a from popfull f.fullB
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply (Table.origin s).odd (P:=Q) (b:=2) _ (by omega) _ _ rfl
  · refine ⟨duoFrame f.toFrame (by omega) (by omega),
      (b _ (by omega) (by omega)).mpr (by omega),
      fun p=>by have := (b _ (by omega) (by omega)).mp p;omega,
      (w _ (by omega)).mpr (by omega),?_,?_⟩
    · intro z p;by_cases t : 2*a≤z
      · have := (w _ t).mp p;omega
      omega
    exact fun _ p j=>by have := (w _ (by omega)).mp p;omega
  · have cnt := cutCount (P:=Q) (l:=2*a+k a c+1) (r:=3*a-2) (x:=2*a+i) (by omega) (by omega)
      (by intro z j t;rw [w z (by omega)];omega)
    unfold Hall.F
    rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),
      Gap.add _ (l:=2*a+k a c+1) (j:=3*a-2) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (r:=2*a+k a c+1) (by intro z j t p;have := (w _ (by omega)).mp p;omega),
      pop0 (l:=3*a-2) (by intro z j t p;have := (w _ (by omega)).mp p;omega)]
    omega
  refine ⟨survives ((b _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  intro t l p;have := (b _ (by omega) (by omega)).mp p.1
  exact p.2 (.inl (by omega))

theorem Scar.last (s : Size a c) (f : Scar a c i P) (h : P (3*a-3) → k a c<i) :
    ¬goodAt a c off P (2*a-1) := by
  have := s.width;have := s.offset
  by_cases p : P (3*a-2)
  · exact refute (lastB s (Table.highRule s) (common s).hall f.toFrame (f.row s) p)
  by_cases q : P (3*a-3)
  · exact refute (f.bOne s (h q) q p)
  by_cases u : i=a-4
  · subst i;exact refute (f.endFew s p q)
  exact refute (f.tail (r:=c-5) s (.inl rfl) p (by simp [q];omega) (by omega))

#print axioms Scar.last

end
end NearPass.Index
