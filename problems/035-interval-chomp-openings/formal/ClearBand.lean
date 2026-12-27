import Uncover
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

/-- No B at the hinge or the low indices immediately preceding it. -/
structure Span (a c r m : Nat) (P : Board) : Prop extends Roof a c r m P where
  absent : ∀ j, j<a → T a P j → j+1<edge r m ∨ r<j

theorem Span.stable (s : Span a c r m P) (x) : Span a c r m (cut a c P x) :=
  ⟨s.stay _, fun j k p => s.absent j k p.1⟩

theorem Span.rail (s : Span a c r m P) (k : r<j) (u : j<a) (p : T a P j) :
    P (edge r m-1) ∧ band r m P := by
  have := s.length; have := s.size; have := s.away
  have t (x) (d : edge r m-1≤x) (v : x<r+2) : P x :=
    s.fieldCap.force j u (show T a (cap a P) j from ⟨p,by omega⟩) x
      (by omega) (by unfold edge at *; omega) |>.1
  exact ⟨t _ (by omega) (by unfold edge; omega),fun x l b => t _ (by omega) b⟩

theorem Roof.names (s : Roof a c r m P) (p : top a P j) : four r P := by
  have := s.limit j p
  have := s.away; have := s.eq; have := s.size; have := s.length
  intro x h k
  exact s.closed _ p _ (by unfold D; omega)

theorem Span.clear (s : Span a c r m P) (n : ¬LowBoard a c r P) :
    (∃ j, top a P j) ∨ endRow a P ∧ ∃ j, r<j ∧ j<a ∧ T a P j := by
  by_cases e : ∃ j, top a P j
  · exact .inl e
  have d : endRow a P := fun j p => e ⟨j,p⟩
  refine .inr ⟨d,?_⟩
  apply Classical.byContradiction; intro z
  have f := s.field d
  apply n
  refine ⟨f,?_⟩
  intro x t; have := f.bound _ t
  apply Nat.lt_of_not_ge; intro l
  obtain ⟨j,rfl⟩ : ∃ j,x=a+j := ⟨x-a,by omega⟩
  have := s.absent j (by omega) t
  have := s.away; have := s.size
  unfold edge at *
  exact z ⟨j,by omega,by omega,t⟩

theorem Veil.forced (s : Veil a c r m J) (h : Span a c r m P) (e : J P) :
    LowBoard a c r P := by
  apply Classical.byContradiction; intro n
  rcases h.clear n with ⟨j,t⟩|⟨_,j,k,u,p⟩
  · exact s.fresh (h.names t) e
  exact s.complete (h.rail k u p).2 e

theorem Veil.railAfter (s : Veil a c r m J) (h : band r m P) (e : J (cut a c P x)) :
    edge r m≤x ∧ x<r+2 := by
  have := s.coord
  apply Classical.byContradiction; intro v
  apply s.complete _ e
  intro j d u
  exact (beforeBot _ (by omega)).mpr ⟨h j d u,by omega⟩

theorem Veil.nameAfter (s : Veil a c r m J) (h : four r P) (e : J (cut a c P x)) :
    r≤x ∧ x<r+4 := by
  have := s.coord
  apply Classical.byContradiction; intro v
  apply s.fresh _ e
  intro j d u
  exact (beforeBot _ (by omega)).mpr ⟨h j d u,by omega⟩

theorem Veil.single (s : Veil a c r m J) (h : band r m P) (t : four r P)
    (x) : ¬J (cut a c P x) := by
  intro e
  obtain ⟨d,v⟩ := s.railAfter h e
  have := s.coord; have := s.em
  have u : strip r m P=r+2-edge r m := popfull h
  have := s.lower d v (h _ d v)
  apply s.oddMark e (by unfold edge at *; omega)
  have v (j) (f : r≤j) (k : j<r+4) (n : j≠x) : cut a c P x j :=
    (beforeBot _ (by omega)).mpr ⟨t _ f k,n⟩
  refine ⟨?_,v _ (by omega) (by omega) (by omega),v _ (by omega) (by omega) (by omega)⟩
  by_cases q : x=r
  · exact .inr (v _ (by omega) (by omega) (by omega))
  exact .inl (v _ (by omega) (by omega) (Ne.symm q))

end
end Layers
