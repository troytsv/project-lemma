import NearLineMiddlePassStencil
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}

variable {b : Bool}

theorem value (s : NearRim.Size a c) (v : After a c b P)
    (l : 3*a-3≤x) (r : x≤3*a) (d : x≠move a b)
    (h : marks a c (cut a c P x)=flags n) (g : Base a c) :
    goodAt a c off P x ↔ rule n (tail a (cut a c P x)) :=
  (and_iff_right (afterRange s v (by have := s.width;have := s.offset;omega)
    (by have := s.width;have := s.offset;omega) d)).trans (result s g (stamp s v l r d h))

theorem lbool (s : NearRim.Size a c) (f : After a c b P)
    (l : 3*a-3≤x) (r : x≤3*a)
    {y : Bool} (e : move a y=max x (move a b)) :
    (tail a (cut a c P x)).l ↔ L a c y P := by
  have := s.width;have := s.offset
  have ne : 3*a-2≤move a b ∧ move a b≤3*a := by unfold move;split <;>omega
  have j : low a c y=max x (move a b)+2*a+1-c := by unfold low;rw [e]
  have cnt : pop (cut a c P x) (4*a) (5*a-4)=pop P (low a c y) (5*a-4) := by
    rw [Gap.add _ (j:=low a c y) (by omega) (by omega),
      pop0 (l:=4*a) (by
        intro i v w p;have := f.clip i p.1;have := p.2;unfold D at *;omega),Nat.zero_add]
    apply popEq
    intro i v w
    exact ⟨fun p=>p.1,fun p=>⟨p,by unfold D;omega⟩⟩
  simp [tail,L,cnt]

theorem high (s : NearRim.Size a c) (_l : 3*a-3≤x) (r : x≤3*a)
    (i₀ : 5*a-4≤i) (i₁ : i<x+2*a) :
    cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  exact ⟨fun v=>v.1,fun v=>⟨v,by unfold D;omega⟩⟩

theorem hbool (s : NearRim.Size a c) (l : 3*a-3≤x) (r : x≤3*a) :
    (tail a (cut a c P x)).h ↔ P (5*a-4) := by
  simp only [tail,decide_eq_true_eq]
  have := s.width;have := s.offset
  exact high s l r (Nat.le_refl _) (by omega)

theorem ubool (s : NearRim.Size a c) (l : 3*a-2≤x) (r : x≤3*a) :
    (tail a (cut a c P x)).u ↔ P (5*a-3) := by
  have := s.width;have := s.offset
  simp only [tail,decide_eq_true_eq]
  exact high s (by omega) r (by omega) (by omega)

theorem vbool (s : NearRim.Size a c) (l : 3*a-1≤x) (r : x≤3*a) :
    (tail a (cut a c P x)).v ↔ P (5*a-2) := by
  have := s.width;have := s.offset
  simp only [tail,decide_eq_true_eq]
  exact high s (by omega) r (by omega) (by omega)

end
end NearPass.Table
