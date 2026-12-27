import CoastPassBasis
import CrestPass
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem oddQ (s : Bounds a c k n) (h : earlier a c n P)
    (hi : i<n) (oi : i%2=1) (l : k≤j) (u : j≤k+n) (d : j=k ∨ i+1=n) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply reply s h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  refine CrestPass.short s.toSize s.e s.l s.w (retain s h (by omega) (by omega))
    hi oi l u d ?_ ?_
  · intro t v
    unfold duo cut D
    simp only [low s h (by omega : 2*a≤3*a+t) (by omega),true_and]
    omega
  intro t
  unfold duo cut D
  constructor
  · rintro ⟨⟨_,_⟩,_⟩;omega
  intro v
  exact ⟨⟨low s h (by omega) (by omega),by omega⟩,by omega⟩

theorem capQ (s : Bounds a c k n) (h : earlier a c n P) (g : Gaps a c k n) :
    Answer a c P (3*a+n) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply reply s h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  refine g.pair (retain s h (by omega) (by omega)) ?_ ?_
  · intro t v
    unfold duo cut D
    simp only [low s h (by omega : 2*a≤3*a+t) (by omega),true_and]
    omega
  intro t
  unfold duo cut D
  constructor
  · rintro ⟨⟨_,_⟩,_⟩;omega
  intro v
  exact ⟨⟨low s h (by omega) (by omega),by omega⟩,by omega⟩

theorem lagQ (s : Bounds a c k n) (h : earlier a c n P) (g : Gaps a c k n)
    (v : slot n i) (l : 1≤j) (u : j<i) (d : i≤j+2) :
    Answer a c P (3*a+i) (5*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold slot at v
  apply reply s h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  refine g.lag (retain s h (by omega) (by omega)) v l u d ?_ ?_
  · intro t w
    unfold duo cut D
    simp only [low s h (by omega : 2*a≤3*a+t) (by omega),true_and]
    omega
  intro t
  unfold duo cut D
  constructor
  · rintro ⟨⟨_,_⟩,_⟩;omega
  intro w
  exact ⟨⟨low s h (by omega) (by omega),by omega⟩,by omega⟩

theorem capA (s : Bounds a c k n) (h : earlier a c n P)
    (g : ∀ {P}, Room a c (3*a) P →
      (∀ t, t<a → (P (3*a+t) ↔ t≠n+1)) → (∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) → Loss a c off P) :
    Answer a c P (4*a) (3*a+(n+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply reply s h (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  refine g (retain s h (by omega) (by omega)) ?_ ?_
  · intro t w
    unfold duo cut D
    simp only [low s h (by omega : 2*a≤3*a+t) (by omega),true_and]
    omega
  intro t
  unfold duo cut D
  constructor
  · rintro ⟨⟨_,_⟩,_⟩;omega
  intro w
  exact ⟨⟨low s h (by omega) (by omega),by omega⟩,by omega⟩

#print axioms oddQ
#print axioms capQ
#print axioms lagQ
#print axioms capA
end
end Screen.Coast
