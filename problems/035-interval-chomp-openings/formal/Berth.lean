import NoLast
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {e : Nat}

theorem Pier.band1 (σ : Pass a c) (s : Pier a c r m e P) (v : i<a) (p : T a P i)
    (l : m≤j) (k : j≤r) (d : i≠j) (z : e=1) (i0 : 1<i)
    (jj : j=r ∨ i=r) : failed a c σ.J P (a+i) := by
  have := s.big; have := s.length; have := s.away
  have u : j<a := by omega
  have q := (s.rest j (by omega)).mpr (by omega)
  have p1 := (tuckB r v).mpr p
  have q1 := (tuckB r u).mpr q
  let Q := duo a c (tuck a r P) (a+i) (a+j)
  have f : Deck a c r m Q := s.trim.pairB v u p1 q1 d
  apply reply ((topMove v u).mpr ⟨q,Ne.symm d⟩)
  change Loss a c σ.J (drop2 a c P i j)
  rw [s.roofBand l k]
  obtain ⟨w,j0,x⟩ : ∃ w, 1≤w ∧ ((w=1 ∧ r<i) ∨ (w=2 ∧ i≤r)) :=
    if t : r<i then ⟨1,by omega,.inl ⟨rfl,t⟩⟩ else ⟨2,by omega,.inr ⟨rfl,by omega⟩⟩
  have eq : Layers.left a Q w=1 := by
    unfold Layers.left Q
    rw [keepBoth (by omega) v u (by omega) (by omega)]
    refine popSingle (x:=0) (by omega) (by omega) (s.get (by omega) (by omega)) ?_
    intro y _ b h; have := (s.rest y (by omega)).mp h.1; omega
  have endP : right a r Q w%2=1 := by
    obtain ⟨g,t⟩ := s.second
    rcases x with ⟨rfl,h⟩|⟨rfl,h⟩
    · have f0 := popDiff (l:=r+1) (c:=c) (Nat.le_refl _) v u p1 q1 d
      rw [inBand,ite_eq_left (show r+1≤i ∧ i<a by omega),inBand,
        ite_eq_right (show ¬(r+1≤j ∧ j<a) by omega)] at f0
      unfold right at g; unfold right Q; omega
    rw [right,show Q=duo a c (tuck a r P) (a+i) (a+j) from rfl,
      keepBoth (by omega) v u (by omega) (by omega)]
    exact t
  refine Layers.lone σ (P:=Q) (w:=w) ⟨f,?_,(Tpair v u s.posA).mpr
    ⟨s.get (by omega) (by omega),by omega,by omega⟩,by omega,⟨by rw [eq],endP⟩,?_,?_⟩
  · intro g
    have t := ((s.lowTop 0).mpr ⟨rfl,z⟩)
    exact ⟨fun h => ((s.lowTop g).mp h.1.1).1,by
      rintro rfl; exact ⟨⟨t,by unfold D; omega⟩,by unfold D; omega⟩⟩
  · have p0 := popDiff (l:=m) (u:=r) (c:=c) (by omega) v u p1 q1 d
    have g := s.central
    have := popLe (P:=T a Q) (l:=w) (u:=m)
    unfold centers at g; unfold centers
    have e : inBand m r i+inBand m r j<w := by
      unfold inBand; split <;> split <;> omega
    change pop (T a Q) m r+_+_= _ at p0
    omega
  refine ⟨w,by omega,by omega,.inl rfl,?_⟩
  intro t b h
  have n : ¬T a Q t := fun k => by have := (s.rest t (by omega)).mp k.1.1.1; omega
  exact iff_of_false n (by omega)
end
end Layers
