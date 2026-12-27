import Corners
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem Ready.frame (s : Params a c r m) (h : Ready a c m P) :
    Shelf a c r m (tuck a a P) := by
  have := s.size
  exact ⟨s,fun _ p => by have := p.2; omega,
    fun _ p _ d => ⟨readyClosed h _ p.1 _ d,by have := p.2; unfold D at *; omega⟩,
    fun _ d => ⟨h.get (by omega),by omega⟩⟩

theorem shave (a c r : Nat) (P : Board) (u : x≤r) :
    cut a c P x=cut a c (tuck a r P) x := by
  funext y; apply propext
  exact ⟨fun p => ⟨⟨p.1,by have := p.2; unfold D at *; omega⟩,p.2⟩,fun t => ⟨t.1.1,t.2⟩⟩

theorem Pass.first (σ : Pass a c) (s : Params a c r m) (h : Ready a c m P) (u : x<a) :
    failed a c σ.J P x := by
  have z := Ready.frame s h
  have := s.away; have := s.length; have := s.size
  unfold failed
  rw [shave a c a P (Nat.le_of_lt u)]
  by_cases l : x≤r
  · rw [z.early l]
    apply σ.early z.base l
    unfold losesAfter
    rw [← z.early l,← shave a c a P (Nat.le_of_lt u)]
    exact firstRow s h u
  apply z.late σ (by omega) u (j:=m) (by omega) (by omega)
  rw [left,popfull (l:=0) (r:=m),Nat.sub_zero,s.em]
  intro i _ b
  exact (tuckB _ (by omega)).mpr ⟨h.get (by omega),by omega⟩

theorem Pass.third (σ : Pass a c) (s : Params a c r m) (h : Ready a c m P) (l : j<m-3) :
    failed a c σ.J P (2*a+j) := by
  have := s.away; have := s.length; have := s.size
  have z := Ready.frame s h
  apply reply (y:=m-3) ⟨h.get (by omega),by unfold D; omega⟩
  rw [swap,duo,shave a c a P (by omega : m-3≤a),z.early (by omega),←duo,swap]
  apply (σ.attack (z.base.up (x:=2*a+j) (by omega)) (x:=m-3) (by omega) (by omega)).mpr
  rw [←duo,swap,duo,←z.early (by omega),←shave a c a P (by omega : m-3≤a)]
  exact (arc s h (i:=m-3) (by have := s.em; omega) (by omega)).endC j l

theorem guarded (σ : Pass a c) (s : Params a c r m) (sz : 6≤m)
    (h : Ready a c m P) (k : x<wall a m) : failed a c σ.J P x := by
  have := s.length
  by_cases low : x<a
  · exact σ.first s h low
  by_cases mid : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    by_cases l : i≤r
    · exact nearB σ s h l
    obtain ⟨t,rfl⟩ : ∃ t, i=r+t := ⟨i-r,by omega⟩
    exact farB σ s h sz (by omega : t<m)
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  unfold wall at k
  exact σ.third s h (by omega : i<m-3)
#print axioms guarded
end
end Layers
