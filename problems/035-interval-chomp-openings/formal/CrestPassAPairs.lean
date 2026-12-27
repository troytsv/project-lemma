import CrestPassAFan
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline

theorem pairA (sz : Size a c k n) (h : Fan a c k n i P) (odd : x%2=1) (p : P (4*a+x)) :
    P (4*a+(x+1)) ∧ ¬D a c (4*a+x) (4*a+(x+1)) ∧
    Fan a c k n i (duo a c P (4*a+x) (4*a+(x+1))) := by
  have :=sz.big;have :=sz.sum;have :=sz.offset;have :=sz.wide
  let R := duo a c P (4*a+x) (4*a+(x+1))
  have q (t) (lt : t<4*a+x) : R t ↔ P t :=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have b (t) : R (4*a+t) ↔ P (4*a+t) ∧ t≠x ∧ t≠x+1 := by
    constructor
    · intro v
      exact ⟨v.1.1,fun e=>v.1.2 (.inl (by omega)),fun e=>v.2 (.inl (by omega))⟩
    rintro ⟨v,g,l⟩
    have :=h.bound _ v
    exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
  simp only [R] at q b
  refine ⟨(h.paired _ odd).mp p,by unfold D;omega,
    kept sz h.f (by omega) (by omega),h.atI,
    fun t z u=>(q _ (by omega)).trans (h.q t z u),
    (q _ (by omega)).trans h.top,
    (q _ (by omega)).trans (h.link.trans (q _ (by omega)).symm),
    fun v=>h.miss v.1.1,fun t v=>h.bound _ v.1.1,?_⟩
  intro t o
  rw [b,b,h.paired t o]
  exact and_congr_right fun _=>by omega

def Step (k n i x y j : Nat) :=
  (x=n-1 ∧ y=n ∧ j=i) ∨
  (i=k+n ∧ y=k+n ∧ j=x ∧ ((3≤x ∧ x<n-1 ∧ x%2=1) ∨ (n+2≤x ∧ x<k+n)))

theorem pairQ (sz : Size a c k n) (e : n%2=0) (w : n+5≤k)
    (h : Fan a c k n i P) (l : Step k n i x y j) (p : P (3*a+x)) :
    P (3*a+y) ∧ ¬D a c (3*a+x) (3*a+y) ∧
    Fan a c k n j (duo a c P (3*a+x) (3*a+y)) := by
  unfold Step at l
  have :=sz.big;have :=sz.sum;have :=sz.offset;have :=h.atI
  let R := duo a c P (3*a+x) (3*a+y)
  have q (t) (u : t≤k+n) : R (3*a+t) ↔ P (3*a+t) ∧ t≠x ∧ t≠y := by
    constructor
    · intro v; exact ⟨v.1.1,fun g=>v.1.2 (.inl (by omega)),fun g=>v.2 (.inl (by omega))⟩
    rintro ⟨v,g,b⟩
    exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
  have b (t) : R (4*a+t) ↔ P (4*a+t) ∧ t<x := by
    constructor
    · intro v
      have :=h.bound _ v.1.1
      exact ⟨v.1.1,Nat.lt_of_not_ge fun g=>v.1.2 (by unfold D;omega)⟩
    rintro ⟨v,g⟩
    have :=h.bound _ v
    exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
  simp only [R] at q b
  refine ⟨?_,by unfold D;omega,kept sz h.f (by omega) (by omega),by omega,
    ?_,?_,?_,fun v=>h.miss v.1.1,fun t v=>h.bound _ v.1.1,?_⟩
  · rcases l with ⟨rfl,rfl,_⟩|⟨t,rfl,_⟩
    · exact h.link.mpr p
    exact h.top.mpr t
  · intro t z u
    rw [q _ (by omega),h.q t z u]
    unfold Zone at z;omega
  · rw [q _ (by omega),h.top]; omega
  · rw [q _ (by omega),q _ (by omega),h.link]
    exact and_congr_right fun _=>by omega
  intro t o
  rw [b,b,h.paired _ o]
  exact and_congr_right fun v=>by have :=h.bound _ v;omega
#print axioms pairA
#print axioms pairQ
end Incline
end
end Current.Wide.Arch.CrestPass
