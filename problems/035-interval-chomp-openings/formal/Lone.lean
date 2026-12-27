import PassSteps
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def series (a w : Nat) (P : Board) :=
  ∃ t, 0<t ∧ t≤w ∧ (t=w ∨ t%2=1) ∧ ∀ i, 0<i → i<w → (T a P i ↔ t≤i)

structure Lone (a c r m w : Nat) (P : Board) : Prop extends Deck a c r m P where
  row : ∀ k, top a P k ↔ k=0
  firstB : T a P 0
  small : w<m
  att : pair a r P w
  rent : pop (T a P) w m < centers a m r P
  pre : series a w P

theorem Lone.sole (s : Lone a c r m w P) : top a P 0 := (s.row _).mpr rfl
theorem Lone.first (s : Lone a c r m w P) : 0<w :=
  (pair.ext s.toParams (by have := s.away; have := s.small; omega) s.att).1

theorem Lone.after (σ : Pass a c) (s : Lone a c r m w P) (l : x≤r) (e : pair a r P x) :
    Loss a c σ.J (duo a c P (2*a+0) x) := by
  apply σ.hit (s.top 0).toBase _ l (e.onTop (Nat.le_trans l s.wide) _ _) ((keepAB _ _ _ _).2 0 s.posA |>.mpr s.firstB)
  intro j q
  exact q.2 (.inl (by rw [(s.row j).mp q.1]))

theorem Lone.moveA (σ : Pass a c) (s : Lone a c r m w P) (u : x<a) : failed a c σ.J P x := by
  have := s.size; have := s.cm
  by_cases v : x≤r
  · by_cases d : pair a r P x
    · obtain ⟨_,_⟩ := pair.ext s.toParams v d
      apply reply (y:=2*a+0) ⟨s.sole,by unfold D; omega⟩
      rw [swap]; exact s.after σ v d
    exact σ.early s.toBase v (s.early v d)
  have := s.rent
  exact σ.center s.toBase (by omega) u (by omega) (fun i h => by rw [(s.row i).mp h]; omega)

theorem Lone.moveC (σ : Pass a c) (s : Lone a c r m w P) (p : top a P i) :
    failed a c σ.J P (2*a+i) := by
  obtain rfl := (s.row i).mp p
  have := s.length; have := s.away; have := s.small
  exact reply (y:=w) ⟨s.floor w (by omega),by unfold D; omega⟩ (s.after σ (by omega) s.att)
end
end Layers
