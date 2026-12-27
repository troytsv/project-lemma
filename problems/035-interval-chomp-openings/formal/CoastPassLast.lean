import CoastPassSimple
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

theorem twinA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (p : high a P (n-2)) (q : high a P (n-1)) :
    Answer a c P (4*a+n) (4*a+(k+n)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine clean s h (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ (by omega) g.both
  intro t v
  rw [partialRow s h v]
  unfold band;simp only [p,q,and_true];omega

theorem bareA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (l : n-1≤j) (u : j≤n) (p : ¬high a P (n-2)) (q : ¬high a P (n-1)) :
    Answer a c P (4*a+n) (4*a+(k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine clean s h (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ (by omega) (g.neither j l u)
  intro t v
  rw [partialRow s h v]
  unfold band;simp only [p,q,and_false,or_false]

theorem splitA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (d : ¬(high a P (n-2) ↔ high a P (n-1))) :
    Answer a c P (4*a+n) (4*a+a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨j,l,u,r⟩:∃ j, n-2≤j ∧ j<n ∧ ∀ t, t<n → (high a P t ↔ t<n-2 ∨ t=j) := by
    by_cases p : high a P (n-2)
    · have q : ¬high a P (n-1) := fun q=>d (iff_of_true p q)
      refine ⟨n-2,by omega,by omega,?_⟩
      intro t e;rw [partialRow s h e];unfold band;simp [p,q]
    have q : high a P (n-1) := Classical.byContradiction (fun q=>d (iff_of_false p q))
    refine ⟨n-1,by omega,by omega,?_⟩
    intro t e;rw [partialRow s h e];unfold band;simp [p,q]
  refine frontA s h (by omega) (by omega) (by omega) (by omega) ?_ (g.split j l u)
  intro t
  unfold kept
  by_cases v : t<n
  · rw [r t v];omega
  constructor
  · rintro ⟨_,_,_⟩;omega
  omega

theorem ridge (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (l : 1≤i) (v : i≤k) (p : goodAt a c off P (4*a+i)) : slot n i := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases y : n<i
  · exact False.elim (((middleA s h g y v).flip (by unfold D;omega)).reject p)
  by_cases u : i=n
  · subst i
    by_cases d : high a P (n-2) ↔ high a P (n-1)
    · by_cases a₀ : high a P (n-2)
      · exact False.elim ((twinA s h g a₀ (d.mp a₀)).reject p)
      exact False.elim ((bareA s h g (j:=n) (by omega) (by omega) a₀ (mt d.mpr a₀)).reject p)
    exact False.elim ((splitA s h g d).reject p)
  by_cases o : i%2=1
  · by_cases t : i=n-1 → high a P (n-2)
    · exact False.elim ((crossA s h g (by omega) o (.inl rfl) t).reject p)
    have t₁ : i=n-1 := Classical.byContradiction fun m=>t (fun z=>False.elim (m z))
    subst i
    exact False.elim ((lateA s h g (fun z=>t (fun _=>z))).reject p)
  unfold slot;omega

#print axioms ridge
end
end Screen.Coast
