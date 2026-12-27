import LonePairs
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Lone.leave (σ : Pass a c) (s : Lone a c r m w P) (v : i<a) (u : 0<i) (p : T a P i)
    (e : ∀ b, 0<b → b<w → ¬T a P b)
    (k : (∀ z, w≤z → z<m → T a P z → z=i) ∨ (∀ z, r+w≤z → z<a → T a P z → z=i)) :
    failed a c σ.J P (a+i) := by
  have := s.rd; have := s.length
  have f := s.pairB v s.posA p s.firstB (by omega)
  have g : endRow a (duo a c P (a+i) (a+0)) := (s.up (x:=a+i) (by omega)).no0
  refine reply ((topMove v s.posA).mpr ⟨s.firstB,by omega⟩) (σ.foot f g
    (room.after s.toParams (by have := s.rent; omega) v p s.firstB (by omega)) (f.narrow g ?_))
  intro y l b z h t q
  obtain ⟨q1,q2,q3⟩ := (Tpair v s.posA (by omega)).mp b
  have : w≤y := Nat.le_of_not_gt fun n => e y (by omega) n q1
  rcases k with d|d
  · have : m≤y := Nat.le_of_not_gt fun n => q2 (d y (by omega) n q1)
    omega
  obtain ⟨g1,g2,_⟩ := (Tpair v s.posA t).mp q
  have : z<r+w := Nat.lt_of_not_ge fun n => g2 (d z n t g1)
  omega

theorem Lone.beyond (σ : Pass a c) (s : Lone a c r m w P) (v : i<a) (u : 0<i) (p : T a P i)
    (e : ∀ b, 0<b → b<w → ¬T a P b)
    (ih : ∀ y, cut a c P (a+i) y → Lone a c r m w (duo a c P (a+i) y) →
      Loss a c σ.J (duo a c P (a+i) y)) : failed a c σ.J P (a+i) := by
  have := s.away; have := s.length; have := s.small
  have i0 : w≤i := Nat.le_of_not_gt (fun l => e i u l p)
  by_cases span : i<r+w
  · by_cases ok : ∃ j, w≤j ∧ j<m ∧ T a P j ∧ j≠i
    · obtain ⟨j,l,d,q,t⟩ := ok
      have b : j<a := by omega
      have y := (topMove (c:=c) v b (P:=P)).mpr ⟨q,t⟩
      apply reply y
      refine ih _ y (s.soon v b i0 l p q (Ne.symm t) (by omega) ?_)
      unfold inBand; split <;> split <;> split <;> split <;> omega
    exact s.leave σ v u p e (.inl (fun j l k q => Classical.byContradiction fun n => ok ⟨j,l,k,q,n⟩))
  by_cases ok : ∃ j, r+w≤j ∧ j<a ∧ T a P j ∧ j≠i
  · obtain ⟨j,l,b,q,t⟩ := ok
    have y := (topMove (c:=c) v b (P:=P)).mpr ⟨q,t⟩
    apply reply y
    refine ih _ y (s.soon v b i0 (by omega) p q (Ne.symm t) (by omega) ?_)
    unfold inBand; split <;> split <;> omega
  exact s.leave σ v u p e (.inr (fun j l k q => Classical.byContradiction fun n => ok ⟨j,l,k,q,n⟩))
end
end Layers
