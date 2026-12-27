import Middle
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem Base.floor0 (s : Base a c r m P) : losesAfter a c P 0 := by
  have := s.rd
  have := s.pos
  have f := s.fieldCap
  have n : endRow a (cut a c P 0) := fun _ p => p.2 (.inr (.inr (by omega)))
  unfold losesAfter
  rw [capCut n,testA f (by omega) (by omega) ⟨s.floor _ (by omega),by omega⟩,
    botCap,s.down,s.a0]
  rintro (e|⟨p,_⟩)
  · omega
  · have d := p.1; have : left a (cap a P) 0=0 := rfl; omega

theorem Base.pairFloor (s : Base a c r m P) (l : x<a) (u : y<a) (e : x≠y)
    (z : endRow a (duo a c P x y))
    (v : low a r (duo a c P x y)%2=0) (w : high a r (duo a c P x y)%2=0)
    (g : clear a r (duo a c P x y)) : losesAfter a c P x := by
  have q : cut a c P x y := ⟨s.floor _ u,by unfold D; omega⟩
  have := s.down
  have := s.a0
  have := bd l (s.floor x l) c
  have := bd u q c
  have f : Split a c r (duo a c P x y) := ⟨((s.stay _).stay _).field z,g⟩
  exact answer q ((loss f).mpr (.inl ⟨by unfold duo; omega,v,w⟩))

theorem Base.toRight (s : Base a c r m P) (l : 0<x) (u : x≤r)
    (d : right a r P x%2=0) : losesAfter a c P x := by
  have := s.rd
  have := s.pos
  have := s.eq
  have e : ∀ i, i<r → ¬T a (duo a c P x 0) i :=
    fun i h w => w.2 (by unfold D; omega)
  have z : endRow a (duo a c P x 0) := fun _ w => w.2 (.inr (.inr (by omega)))
  apply s.pairFloor (by omega) (by omega) (by omega) z
  · have t : low a r (duo a c P x 0)=0 := pop0 fun i _ h => e i h
    omega
  · have h : high a r (duo a c P x 0)=high a r (cut a c P x) := by
      apply popEq; intro j l k
      exact and_iff_left (by unfold D; omega)
    rw [h,rightAfter s.toRange u (by omega),d]
  · exact fun i g p => False.elim (e i g p)

theorem Base.toLeft (s : Base a c r m P) (u : x<m)
    (d : left a P x%2=0) : losesAfter a c P x := by
  have := s.away
  have := s.length
  have := s.cm
  have := s.size
  let Q := duo a c P x (m+x)
  have e : ∀ i, r≤i → i<a → ¬T a Q i := by
    intro i l h q; have := q.2; unfold D at this; omega
  have z : endRow a Q := by
    intro j p
    have := p.2
    have := cutFloor s.toCeiling (by omega) p.1
    unfold D at *; omega
  apply s.pairFloor (by omega) (by omega) (by omega) z
  · have h : low a r Q=low a r (cut a c P x) := by
      apply popEq; intro i _ k
      refine ⟨fun w => w.1,fun w => ⟨w,?_⟩⟩
      have := (hitLow s.toRange (by omega) k).mp w
      unfold D; omega
    rw [h,leftAfter s.toRange (by omega) (by omega),d]
  · have t : high a r Q=0 := pop0 e
    rw [t]
  · exact fun _ _ _ i l h p => False.elim (e i l h p)

theorem Base.early (s : Base a c r m P) (u : x≤r)
    (k : ¬pair a r P x) : losesAfter a c P x := by
  by_cases e : x=0
  · exact e.symm ▸ s.floor0
  by_cases h : right a r P x%2=0
  · exact s.toRight (by omega) u h
  have := s.length
  have : x<m := by
    apply Nat.lt_of_not_ge; intro d
    rw [vanishR s.toRange (by omega)] at h
    omega
  unfold pair at k
  exact s.toLeft this (by omega)

theorem Base.clearLate (s : Base a c r m P) (d : r<x) (u : x<a)
    (l : j≤r) (g : x≤j+r) (b : left a P j%2=0)
    (z : j≤x-m ∨ ∀ k, top a P k → k<m) : losesAfter a c P x := by
  have := s.away
  have := s.length
  have := s.cm
  have := s.size
  let Q := duo a c P x j
  have cleared : endRow a Q := by
    intro k h
    have t := cutFloor s.toCeiling u h.1
    have v := cutFloor (s.stay x) (by omega) h
    rcases z with h0|h0
    · omega
    · have := h0 k h.1.1; omega
  have e : ∀ i, r≤i → i<a → ¬T a Q i := by
    intro i h t p
    have := (chop s.toRange d u t).mp p.1
    have := (hitHigh s.toRange l (by omega) h t).mp p
    omega
  apply s.pairFloor u (by omega) (by omega) cleared
  · unfold duo
    rw [leftAfter s.toRange l (by omega),(chopL s.toRange d u).prefix l,b]
  · have t : high a r Q=0 := pop0 e
    rw [t]
  · exact fun _ _ _ i l h p => False.elim (e i l h p)

theorem Base.center (s : Base a c r m P) (d : r<x) (u : x<a)
    (l : m≤j) (g : j<r) (b : T a P j)
    (z : j+1≤x-m ∨ ∀ k, top a P k → k<m) : losesAfter a c P x := by
  have := s.length
  by_cases h : left a P j%2=0
  · exact s.clearLate d u (by omega) (by omega) h (z.imp_left (by omega))
  have e : left a P (j+1)=left a P j+1 := by
    rw [left,pop,ite_eq_left (Nat.zero_le j),bit1 b]; rfl
  exact s.clearLate d u (j:=j+1) g (by omega) (by rw [e]; omega) z

end
end Layers
