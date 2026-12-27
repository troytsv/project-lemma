import FanPassTipEven
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
structure Side (a c v : Nat) (P : Board) : Prop where
  t : P (a-1)
  z : P 0
  o : P 1
  d : ¬P 2
  l : P a
  r : P (a+1)
  shape : rows a c 2 P
  farOdd : far a c 2 P%2=1
  maxPt : last a c 2 P v
  odd : v%2=1

def mode (a c : Nat) (P : Board) :=
  (ground a c P%2=1 ∧ (P (2*a) ↔ P (2*a+1))) ∨
  (ground a c P%2=0 ∧ ¬P (2*a) ∧ P (2*a+1))

theorem Side.move (s : Size a c) (h : Side a c v P)
    (l : 3≤x ∧ x≤v ∨ 2*a≤x) (q : far a c 2 (cut a c P x)%2=1) :
    Side a c v (cut a c P x) := by
  have := s.width;have := s.offset;have := h.maxPt.2.1
  exact ⟨survives h.t (by omega) (by omega),survives h.z (by omega) (by omega),
    survives h.o (by omega) (by omega),fun f => h.d f.1,
    survives h.l (by omega) (by omega),survives h.r (by omega) (by omega),
    fun _ f => h.shape _ f.1,q,h.maxPt.keep ⟨h.maxPt.2.2.1,by unfold D;omega⟩,h.odd⟩

theorem Side.reply (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (n : ground a c P%2=0) (j : ¬P (2*a)) (k : ¬P (2*a+1)) :
    ∃ y, P y ∧ Side a c v (cut a c P y) ∧ mode a c (cut a c P y) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have bv := h.maxPt.2.1;have sv := h.maxPt.1;have ov := h.odd
  have m : ∃ y, 3≤y ∧ y≤v ∧ P y ∧ (y=v ∨ ¬P v) := by
    by_cases w : P v
    · exact ⟨v,by omega,by omega,w,.inl rfl⟩
    have e : pop P 0 3=2 := by
      simp only [pop,bit1 h.z,bit1 h.o,bit0 h.d]; decide
    unfold ground at n
    rw [popAdd _ (j:=v+1) (by omega) (by omega),
      popfull (l:=v+1) (by
        intro z l k
        exact forceA s g h.maxPt.2.2.1 k (by unfold D;omega)),
      popAdd _ (j:=3) (by omega) (by omega)] at n
    obtain ⟨y,l,u,p⟩ := popPoint (P:=P) (l:=3) (r:=v+1) (by omega)
    exact ⟨y,l,by omega,p,.inr w⟩
  obtain ⟨y,l,u,p,e⟩ := m
  have mx := h.maxPt.keep (x:=y) ⟨h.maxPt.2.2.1,by unfold D;omega⟩
  have eq : far a c 2 (cut a c P y)=1 := by
    unfold far
    apply popSingle (by omega) (by omega) mx.2.2.1
    intro z lo hi p
    have b : z≤2*a+1-c+v := by
      by_cases q : z≤2*a+1-c+v
      · exact q
      exact False.elim (mx.2.2.2 (z-(2*a+1-c)) (by omega) (by omega)
        (by rw [Nat.add_sub_of_le (by omega)];exact p))
    have d := p.2;unfold D at d
    rcases e with rfl|e
    · omega
    by_cases eq : z=2*a+1-c+v
    · exact eq
    exact False.elim (e (forceA s g p.1 (by omega) (by unfold D;omega)))
  exact ⟨_,p,h.move s (.inl ⟨l,u⟩) (by rw [eq]),.inl
    ⟨by have := grDrop (a:=a) (c:=c) p (by omega);omega,
      iff_of_false (fun f => j f.1) (fun f => k f.1)⟩⟩

theorem Side.high (s : Size a c) (h : Side a c v P) (l : 2*a≤x) :
    Side a c v (cut a c P x) := by
  apply h.move s (.inr l)
  unfold far;rw [cPop (by omega) (by omega)];exact h.farOdd
#print axioms Side.reply
end
end Rim.Fans
