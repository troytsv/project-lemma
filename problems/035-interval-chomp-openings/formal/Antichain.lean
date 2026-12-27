import Veil
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

theorem Veil.exterior (s : Veil a c r m J) (h : bot a P%2=1)
    (g : strip r m P%2=0) : ∃ y, P y ∧ y<a ∧ (y<edge r m ∨ r+2≤y) := by
  have := s.coord
  apply Classical.byContradiction; intro n
  have lt : pop P 0 (edge r m)=0 :=
    pop0 (fun y _ u p => n ⟨y,p,by omega,.inl u⟩)
  have rt : pop P (r+2) a=0 :=
    pop0 (fun y d u p => n ⟨y,p,u,.inr d⟩)
  unfold bot at h
  rw [Gap.add _ (j:=edge r m) (by omega) (by omega),
    Gap.add _ (l:=edge r m) (j:=r+2) (by omega) (by omega),lt,rt] at h
  unfold strip at g; omega

theorem Veil.takeOne (s : Veil a c r m J) (h : bot a P%2=1) :
    ∃ y, P y ∧ y<a ∧ ¬J (cut a c P y) := by
  have := s.coord
  by_cases g : strip r m P%2=0
  · by_cases e : P (r+3)
    · refine ⟨r+3,e,by omega,?_⟩
      intro z
      exact (s.evenMark z (by rw [s.upper (by omega),g])).2.2.2.2 (Or.inl rfl)
    obtain ⟨y,p,u,k⟩ := s.exterior h g
    have t : strip r m (cut a c P y)=strip r m P := by
      apply popEq; intro j d v; rw [beforeBot _ (by omega)]
      exact and_iff_left (by omega)
    exact ⟨y,p,u,fun z => e (s.evenMark z (by omega)).2.2.2.1⟩
  by_cases e : P (r+1)
  · have := s.lower (by omega) (by omega) e
    exact ⟨r+1,e,by omega,fun z => (s.evenMark z (by omega)).2.1.2 (Or.inl rfl)⟩
  obtain ⟨y,d,u,p⟩ := popPoint (show strip r m P ≠ 0 by omega)
  have := s.lower d u p
  exact ⟨y,p,by omega,fun z => e (s.evenMark z (by omega)).2.1.1⟩

def bottom (a : Nat) (P : Board) := ∀ y, P y → y<a

theorem Veil.bottom (s : Veil a c r m J) (b : Layers.bottom a P) :
    Loss a c J P ↔ bot a P%2=0 ∧ ¬J P := by
  induction k : bot a P using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) : Loss a c J (cut a c P x) ↔
        bot a (cut a c P x)%2=0 ∧ ¬J (cut a c P x) := by
      have := bd (b x p) p c
      exact ih _ (by omega) (fun y q => b y q.1) rfl
    rw [recursion]
    constructor
    · rintro ⟨z,f⟩
      refine ⟨?_,z⟩
      apply Classical.byContradiction; intro d
      obtain ⟨x,p,u,t⟩ := s.takeOne (P:=P) (by omega)
      have := bd u p c
      exact f ⟨_,p,(step _ p).mpr ⟨by omega,t⟩⟩
    rintro ⟨e,z⟩
    refine ⟨z,?_⟩
    rintro ⟨x,p,u⟩
    have := bd (b x p) p c
    have := ((step _ p).mp u).1
    omega

end
end Layers
