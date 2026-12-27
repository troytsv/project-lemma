import CrestPassQuick
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem upperPair (sz : Size a c k n) (h : Shape a c k n i j P)
    (odd : x%2=1) (p : P (4*a+x)) :
    P (4*a+(x+1)) ∧ ¬D a c (4*a+x) (4*a+(x+1)) ∧
    Shape a c k n i j (duo a c P (4*a+x) (4*a+(x+1))) := by
  have :=sz.big;have :=sz.sum;have :=sz.offset;have :=h.hi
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
  refine ⟨(h.paired _ odd).mp p,by unfold D;omega,
    kept sz h.f (by omega) (by omega),h.hi,h.oi,h.ij,h.up,h.flag,
    ?_,fun t v=>h.bound _ v.1.1,?_,?_,?_⟩
  · intro t l
    simp only [R] at q
    rw [q _ (by omega),q _ (by omega),h.q t l]
  · intro t o
    simp only [R] at b
    rw [b,b,h.paired t o]
    exact and_congr_right fun _=>by omega
  · intro t
    simp only [R] at q
    rw [q _ (by omega),q _ (by omega)]
    exact h.same t
  intro t
  exact (q _ (by omega)).mpr (h.lone t)

def LowStep (k n j x : Nat) :=
  (j≠k+n ∧ x=k+n) ∨
  (j=k+n ∧ (x=k+(n-1) ∨ x<n-1 ∧ x%2=1))

theorem clearTop (sz : Size a c k n) (w : n+3≤k)
    (h : Shape a c k n i j P) (l : LowStep k n j x) (p : P (3*a+x)) :
    P (4*a) ∧ ¬D a c (3*a+x) (4*a) ∧
    ∃ u v, Shape a c k n u v (duo a c P (3*a+x) (4*a)) := by
  unfold LowStep at l
  have :=sz.big;have :=sz.sum;have :=sz.offset;have :=h.hi
  have :=h.oi;have :=h.flag;have :=h.ij;have :=h.up
  let R := duo a c P (3*a+x) (4*a)
  have top : ¬R (3*a+(k+n)) := by
    intro v
    rcases l with z|z
    · exact v.1.2 (.inl (by omega))
    have :=(h.q (k+n) (by omega)).mp v.1.1;omega
  have b (t) : R (4*a+t) ↔ P (4*a+t) ∧ 1≤t ∧ t<x := by
    constructor
    · intro v
      have :=h.bound _ v.1.1
      refine ⟨v.1.1,?_,?_⟩
      · exact Nat.le_of_not_gt fun g=>v.2 (.inl (by omega))
      exact Nat.lt_of_not_ge fun g=>v.1.2 (by unfold D;omega)
    rintro ⟨v,g,u⟩
    have :=h.bound _ v
    exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨?_,by unfold D;omega,min i x,if x=k+n then j else max i x,
    kept sz h.f (by omega) (by omega),by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases l with ⟨v,rfl⟩|z
    · exact (h.same v).mpr p
    exact h.lone z.1
  · rw [Nat.min_def]; split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · intro t u
    have a' : R (3*a+t) ↔ P (3*a+t) ∧ t≠x := by
      constructor
      · intro v; exact ⟨v.1.1,fun e=>v.1.2 (.inl (by omega))⟩
      rintro ⟨v,g⟩
      exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
    simp only [R] at a' top
    rw [a',h.q _ u]
    simp only [top,or_false]
    split <;> omega
  · intro t v
    have g:=(b t).mp v;have :=h.bound _ g.1;omega
  · intro t o
    simp only [R] at b
    rw [b,b,h.paired _ o]
    exact and_congr_right fun v=>by have :=h.bound _ v;omega
  · intro _
    exact iff_of_false (fun v=>v.2 (.inl rfl)) top
  intro z
  split at z <;> omega
#print axioms upperPair
#print axioms clearTop
end
end Current.Wide.Arch.CrestPass
