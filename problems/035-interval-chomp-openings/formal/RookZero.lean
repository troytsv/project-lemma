import RookTop
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem missLe {l u : Nat} (L : List Nat) : missing l u L ≤ L.length := by
  induction L with
  | nil => simp [missing]
  | cons i t ih => rw [missing,List.length_cons,inBand]; split <;> omega

theorem Rook.zero (σ : Pass a c) (s : Rook a c r m t P) (l : t≤i) (v : i≤r) :
    played a c σ P i 0 := by
  have := s.big; have := s.last; have := s.length; have := s.away
  have b : i<a := by omega
  have f := s.more b s.posA (s.lowB v) (s.lowB (by omega)) (by omega)
  have n : endRow a (drop2 a c P i 0) := by
    intro j q
    have z := (s.onPair b s.posA j).mp q
    have := s.upper j (by omega) z.1
    omega
  have g := f.low (fun j h => False.elim (n j h))
  have prob := g.paid (by
    have := missLe (l:=m) (u:=r) [i,0,a-1,r+t]
    simp only [List.length_cons,List.length_nil] at this
    omega)
  apply σ.foot g.toDeck n (by unfold centers at prob; unfold room; omega)
  apply g.oddMin n
  intro j e
  have := e.le ((f.list 1 (by omega)).mpr (by simp; omega))
  have := (f.list j (by omega)).mp e.2.1
  simp at this; omega

def reserveB (r m t i : Nat) :=
  t+2=m ∧ i=r+(m-3) ∨ t+3=m ∧ i=r+(m-2)

theorem Rook.evenSpare (σ : Pass a c) (s : Rook a c r m t P) (l : reserveB r m t i) (p : T a P i)
    (e : above a r P%2=0) : failed a c σ.J P (a+i) := by
  have := s.big; have := s.last; have := s.length; have := s.away; have := s.em
  unfold reserveB at l
  have b : i<a := by omega
  have f := s.more b s.posA p (s.lowB (by omega)) (by omega)
  let Q := drop2 a c P i 0
  have n (j) : top a Q j ↔ top a P j ∧ r≤j := by
    unfold Q; rw [s.onPair b s.posA]
    refine ⟨fun h => ⟨h.1,by omega⟩,fun h => ?_⟩
    have := s.upper j h.2 h.1
    have hj : j≠r+t-1 := fun w => s.clearEnd e (w ▸ h.1)
    exact ⟨h.1,by have := h.2; omega⟩
  have hi : above a r Q=above a r P := popEq (fun j d _ => by rw [n,and_iff_left d])
  apply reply ((topMove b s.posA).mpr ⟨s.lowB (by omega),by omega⟩)
  · refine pier σ (e:=0) (P:=Q) ⟨f.toShelf,s.big,by omega,f.par,?_,?_,?_,by rw [hi,e]⟩
    · intro j v
      rw [f.list _ (by omega)]; simp; omega
    · intro j v; rw [n]; omega
    refine .inr ⟨m-3,by omega,by omega,?_⟩
    intro j v
    rw [f.list (r+j) (by omega)]; simp; omega

end
end Layers
