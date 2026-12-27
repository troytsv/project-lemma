import Overhang
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {u : Nat}
theorem Flags.over (σ : Pass a c) (z : Flags a m u v P) (s : Params a c r m) (h : Ready a c m P)
    (sz : 6≤m) (g : corner m u v t)
    (d : m-1≤j) (k : j<r) (p : top a P j)
    (e : ∀ i, m-1≤i → i<j → ¬top a P i) : failed a c σ.J P (a+(r+t)) := by
  have := s.length; have := s.away; have := s.em
  unfold corner at g
  have u1 : t<m := by omega
  obtain ⟨l,u2⟩ := eave s h u1 (by omega) d k e
  have n := riseCount s d k p e u2
  have := z.few h s.size (b:=m-1) (by omega)
  refine played.snd (i:=j+1) ?_ s h (by omega) (by omega) (by omega)
  by_cases t1 : t+1=m
  · apply l.flat σ (by intro w; omega) (by omega) _ (by omega)
    intro x w a0
    have := l.loc w a0
    have := pair.ext s w a0
    omega
  have b := l.bright (by intro w; omega) (w:=m-1) (by omega) (by omega)
    (by omega) (by omega) (.inr (by omega))
  apply b.plus σ (j:=j) _ _ rfl (by omega) _ _ _ _ d
  · intro x w a0
    have := l.loc w a0; have := pair.ext s w a0; omega
  · intro i q
    obtain ⟨r0,w⟩ := (u2 i).mp q
    by_cases d : i<m-1
    · exact .inl d
    exact .inr (Nat.le_antisymm w (Nat.le_of_not_gt fun k => e _ (by omega) k r0))
  · have d0 := (l.bits (x:=2) (by omega) (by omega)).2
    rw [ite_eq_left (show 2≤t by omega)] at d0
    omega
  · exact (l.atB (by omega)).mpr ⟨by omega,by omega⟩
  · exact (u2 0).mpr ⟨h.get (by omega),by omega⟩
  · exact (u2 j).mpr ⟨p,Nat.le_refl _⟩

theorem Flags.ahead (σ : Pass a c) (z : Flags a m u v P) (s : Params a c r m) (h : Ready a c m P)
    (sz : 6≤m) (g : corner m u v t) (vp : pop (top a P) (m-1) r ≠ 0) :
    failed a c σ.J P (a+(r+t)) := by
  obtain ⟨j,l,b,p,e⟩ := popMin vp
  exact z.over σ s h sz g l b p e
#print axioms Flags.ahead
end
end Layers
