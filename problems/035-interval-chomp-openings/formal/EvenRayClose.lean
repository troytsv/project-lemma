import EvenRayPivot
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem Seed.floor (g : Seed a r P) (s : Size a c r m)
    (u : x<a) (h : x<r ∨ r<x ∧ x%2=0) : covered a c P x := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  by_cases l : x=0
  · subst x
    exact (g.lowZero s (Nat.le_refl r) (by omega)).left
  by_cases v : r<x
  · exact (g.ladder s v u (by omega)).right
  by_cases k : x≤m ∨ x%2=1
  · exact (g.stairs s (by omega) (by omega) k).left
  exact (g.roof (i:=x) (j:=x-1) s (by omega) (by omega) (by omega)
    (by intro y; omega) (by omega) (by omega)).left

theorem Seed.high (g : Seed a r P) (s : Size a c r m)
    (l : 1≤j) (u : j+3≤r) : covered a c P (2*a+j) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  have h : ∃ i, m<i ∧ i<r ∧ i%2=0 ∧ i-m≤j ∧ j<i := by
    by_cases w : j≤m
    · exact ⟨m+1,by omega⟩
    exact ⟨j+2-j%2,by omega⟩
  obtain ⟨_,v,q,t,e,b⟩ := h
  exact (g.roof s v (by omega) t (by intro y; omega) e b).right

theorem exceptional (s : Size a c r m) : Loss a c off (E a r) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  refine recursion.mpr ⟨fun e => e,?_⟩
  rintro ⟨x,w⟩
  refine covered.block ?_ w
  have hx := w.1; unfold E at hx
  by_cases u : x<a
  · by_cases k : x=r
    · subst x; exact (shortE (i:=r) (j:=0) s (by omega) (by omega)).left
    by_cases j : r<x ∧ x%2=1
    · exact (longE s j.1 u j.2).left
    exact seedE.floor s u (by omega)
  by_cases t : x<2*a
  · obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
    by_cases l : r≤j
    · exact (seedE.lowZero s l (by omega)).right
    by_cases n : j%2=1
    · exact (shortE (i:=r) s (by omega) (by omega)).right
    exact (shortE (i:=r-1) s (by omega) (by omega)).right
  by_cases v : x=2*a+r-2
  · rw [v]; exact (longE (i:=r+1) s (by omega) (by omega) (by omega)).right
  rw [show x=2*a+(x-2*a) by omega]
  exact seedE.high s (by omega) (by omega)

theorem Block.centre (g : Block a r P) (s : Size a c r m) (l : 0<j) (u : j+1<r) :
    covered a c P (a+j) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  have e : ∃ i, r<i ∧ i<a ∧ i%2=1 ∧ i-r≤j ∧ j≤i-m := by
    by_cases k : j+m≤r+1
    · exact ⟨r+1,by omega⟩
    exact ⟨j+m+j%2,by omega⟩
  obtain ⟨i,v,q,k,w,d⟩ := e
  exact (g.wing s v q k w (by omega) d).right

theorem whole (g : Block a r P) (s : Size a c r m) (x : Nat) (h : x<2*a+r) :
    covered a c P x := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  have w : P (a+r-1) ∧ P (2*a+r-1) := ⟨g _ (by omega),g _ (by omega)⟩
  by_cases u : x<a
  · by_cases k : x=r
    · subst x; exact (g.seed.roof s (i:=r) (j:=r-1) (by omega) (by omega) (by omega)
        (fun _ => w) (by omega) (by omega)).left
    by_cases j : r<x ∧ x%2=1
    · exact (g.wing s j.1 u j.2 (j:=x-r) (by omega) (by omega) (by omega)).left
    exact g.seed.floor s u (by omega)
  by_cases t : x<2*a
  · obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
    by_cases l : r≤j
    · exact (g.seed.lowZero s l (by omega)).right
    by_cases n : j+1=r
    · rw [show a+j=a+r-1 by omega]; exact (reduceE g s (exceptional s)).left
    by_cases z : j=0
    · subst j; exact (g.seed.stairs (i:=1) s (by omega) (by omega) (by omega)).right
    exact g.centre s (by omega) (by omega)
  by_cases z : x=2*a
  · subst x; exact (reduceE g s (exceptional s)).right
  obtain ⟨j,rfl⟩ : ∃ j, x=2*a+j := ⟨x-2*a,by omega⟩
  by_cases t : j+3≤r
  · exact g.seed.high s (by omega) t
  exact (g.seed.roof s (i:=r) (by omega) (by omega) (by omega) (fun _ => w)
    (by omega) (by omega)).right

theorem quiet (s : Size a c r m) : Silent a c allPts (2*a+r) :=
  fun _ g _ h => (whole (fun _ u => g.2.1 _ u True.intro) s _ h).block

theorem evenTail (c4 : 4≤c) (large : 2*c+1≤a) (oa : a%2=1) (ec : c%2=0) :
    Silent a c allPts (3*a-(c-1)) := by
  rw [show 3*a-(c-1)=2*a+(a-(c-1)) by omega]
  exact quiet (m:=c-1) ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

#print axioms whole
#print axioms evenTail

end
end Layers.Ray
