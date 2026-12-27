import Absences
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Line (a c r m b t : Nat) (P : Board) : Prop extends Book a c r m [b,r+t] P where
  positive : 0<b
  endB : b≤r
  endT : t<m

theorem Line.atB (s : Line a c r m b t P) (v : i<a) :
    T a P i ↔ i≠b ∧ i≠r+t := by rw [s.list i v]; simp

theorem Line.beforeB (s : Line a c r m b t P) (h : k≤b) : intactTo a P k := by
  have := s.endB; have := s.rd
  intro i l
  exact (s.atB (by omega)).mpr ⟨by omega,by omega⟩

theorem Line.bits (s : Line a c r m b t P) (l : 0<x) (u : x<m) :
    left a P x + (if b<x then 1 else 0) = x ∧
    right a r P x + (if x≤t then 1 else 0) = m-x := by
  have := s.endB; have := s.away; have := s.length; have := s.endT
  have h := s.left (x:=x) (by omega)
  have k := s.right (x:=x) (by omega)
  simp only [missing,inBand,Nat.add_zero] at h k
  rw [ite_eq_right (show ¬(0≤r+t ∧ r+t<x) by omega),Nat.add_zero] at h
  rw [ite_eq_right (show ¬(r+x≤b ∧ b<a) by omega),Nat.zero_add] at k
  constructor
  · split <;> split at h <;> omega
  · split <;> split at k <;> omega

theorem Line.loc (s : Line a c r m b t P) (l : x≤r) (e : pair a r P x) :
    (t<x ∧ x≤b ∧ x%2=1) ∨ (b<x ∧ x≤t ∧ x%2=0) := by
  obtain ⟨p,q⟩ := pair.ext s.toParams l e
  obtain ⟨h,k⟩ := s.bits p q
  have := s.em
  obtain ⟨g,d⟩ := e
  split at h <;> split at k <;> omega

theorem Line.spot (s : Line a c r m b t P) (u : t<w) (l : w≤b) (k : w<m)
    (h : w%2=1) : pair a r P w := by
  obtain ⟨d,g⟩ := s.bits (x:=w) (by omega) k
  have := s.em
  unfold pair
  rw [ite_eq_right (show ¬b<w by omega)] at d
  rw [ite_eq_right (show ¬w≤t by omega)] at g
  omega

theorem Line.bulk (_s : Line a c r m b t P) : missing m r [b,r+t] ≤ 1 := by
  simp only [missing,inBand,Nat.add_zero]
  split <;> split <;> omega
theorem Line.across (s : Line a c r m b t P)
    (k : b<m → ∀ i, top a P i → i<m) : transverse a r m P := by
  by_cases e : b<m
  · exact s.back (k e) (Nat.lt_of_le_of_lt s.bulk (by have := s.size; omega))
  exact s.cross (s.beforeB (by omega))

theorem Line.bright (s : Line a c r m b t P) (k : b<m → ∀ i, top a P i → i<m)
    (u : t<w) (l : w≤b) (q : w<m) (h : w%2=1) (z : b<m ∨ 1<w) :
    Bright a c r m w P := by
  refine ⟨s.toDeck,q,h,s.beforeB l,s.spot u l q h,s.across k,s.middleFee (by omega) ?_⟩
  rcases z with z|z
  · simp only [missing,inBand,Nat.add_zero]
    split <;> split <;> omega
  exact Nat.lt_of_le_of_lt s.bulk z

theorem Line.flat (σ : Pass a c) (s : Line a c r m b t P)
    (k : b<m → ∀ i, top a P i → i<m) (l : 1<b) (h : safe a r P)
    (q : num a P%2=0) : Loss a c σ.J P := by
  have := s.size; have := s.length; have := s.away
  refine flatRoof σ ⟨s.toDeck,s.paid (by have := s.bulk; omega),h,s.across k,s.beforeB (by omega : 1≤b) 0 (by omega),
    s.beforeB (by omega : 2≤b) 1 (by omega),s.many ?_,q⟩
  simp only [missing,inBand,Nat.add_zero]
  split <;> split <;> omega
end
end Layers
