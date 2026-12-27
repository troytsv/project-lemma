import Lone
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Lone.two (s : Lone a c r m w P) (v : i<a) (b : j<a)
    (u : 0<i) (k : 0<j) (p : T a P i) (q : T a P j) (d : i≠j)
    (l : i<w ↔ j<w) (h : r+w≤i ↔ r+w≤j)
    (t : inBand m r i + inBand m r j ≤ inBand w m i + inBand w m j)
    (e : series a w (duo a c P (a+i) (a+j))) :
    Lone a c r m w (duo a c P (a+i) (a+j)) := by
  have := s.away; have := s.small; have := s.length
  have f := s.pairB v b p q d
  refine ⟨f,?_,(Tpair v b s.posA).mpr ⟨s.firstB,by omega,by omega⟩,s.small,?_,?_,e⟩
  · intro y
    refine ⟨fun z => (s.row y).mp z.1.1,?_⟩
    rintro rfl
    exact ⟨⟨s.sole,by unfold D; omega⟩,by unfold D; omega⟩
  · obtain ⟨g,z⟩ := s.att
    have e1 := popDiff (l:=0) (u:=w) (c:=c) (by omega) v b p q d
    have e2 := popDiff (l:=r+w) (c:=c) (Nat.le_refl _) v b p q d
    unfold pair left right at *
    constructor
    · unfold inBand at e1; split at e1 <;> split at e1 <;> omega
    · unfold inBand at e2; split at e2 <;> split at e2 <;> omega
  · have d1 := popDiff (l:=w) (u:=m) (c:=c) (by omega) v b p q d
    have d2 := popDiff (l:=m) (u:=r) (c:=c) (by omega) v b p q d
    have d3 := s.rent
    unfold centers at *
    omega

theorem Lone.soon (s : Lone a c r m w P) (v : i<a) (b : j<a)
    (u : w≤i) (k : w≤j) (p : T a P i) (q : T a P j) (d : i≠j)
    (h : r+w≤i ↔ r+w≤j)
    (t : inBand m r i + inBand m r j ≤ inBand w m i + inBand w m j) :
    Lone a c r m w (duo a c P (a+i) (a+j)) := by
  have := s.first
  refine s.two v b (by omega) (by omega) p q d (by omega) h t ?_
  obtain ⟨z,y,l,e,len⟩ := s.pre
  refine ⟨z,y,l,e,fun x v1 l1 => ?_⟩
  rw [Tpair v b (by omega),len x v1 l1,and_iff_left (by omega)]
end
end Layers
