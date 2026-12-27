import CoastPassBaseA
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

structure Simple (a c k n : Nat) : Prop where
  middle : ∀ j, n<j → j≤k → Loss a c off (back a c 1 j (fun t=>t<1))
  cross : ∀ i j, i≤n-1 → i%2=1 → (j=i ∨ j=i+1) →
    Loss a c off (back a c i (k+j) (fun t=>t<i))
  late : Loss a c off (back a c (n-1) (k+(n-2)) (fun t=>t<n-2))
  both : Loss a c off (back a c n (k+n) (fun t=>t<n))
  neither : ∀ j, n-1≤j → j≤n →
    Loss a c off (back a c n (k+j) (fun t=>t<n-2))
  split : ∀ j, n-2≤j → j<n →
    Loss a c off (back a c n a (fun t=>1≤t ∧ (t<n-2 ∨ t=j)))

theorem clean (s : Bounds a c k n) (h : earlier a c n P)
    (pos : 1≤i) (l : i≤n) (b : n+i≤j) (u : j≤k+i+1) (r : j<a)
    (row : ∀ t, t<i → (high a P t ↔ t<x)) (xx : x≤i)
    (z : Loss a c off (back a c i j (fun t=>t<x))) :
    Answer a c P (4*a+i) (4*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine frontA s h pos (by omega) (by omega) (by omega) ?_ z
  intro t
  unfold kept
  by_cases p : t<i
  · rw [row t p];omega
  constructor
  · rintro ⟨_,_,_⟩;omega
  omega

theorem middleA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (l : n<j) (u : j≤k) : Answer a c P (4*a+1) (4*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine clean s h (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ (by omega) (g.middle j l u)
  intro t v
  exact iff_of_true (low (x:=5*a+t) s h (by omega) (by omega)) v

theorem crossA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (l : i≤n-1) (o : i%2=1) (z : j=i ∨ j=i+1)
    (p : i=n-1 → high a P (n-2)) :
    Answer a c P (4*a+i) (4*a+(k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine clean s h (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ (by omega) (g.cross i j l o z)
  intro t v
  rw [partialRow s h (by omega)]
  refine iff_of_true ?_ v
  by_cases t₀ : t<n-2
  · exact .inl t₀
  exact .inr (.inl ⟨by omega,p (by omega)⟩)

theorem lateA (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (p : ¬high a P (n-2)) :
    Answer a c P (4*a+(n-1)) (4*a+(k+(n-2))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine clean s h (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ (by omega) g.late
  intro t v
  rw [partialRow s h (by omega)]
  unfold band; simp only [p,and_false,false_or];omega

#print axioms middleA
#print axioms crossA
#print axioms lateA
end
end Screen.Coast
