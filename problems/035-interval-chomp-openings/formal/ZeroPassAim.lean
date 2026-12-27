import ZeroPassHighTrace
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat}

def aim (k m L n : Nat) := if L%2=n then m+1 else k+(L+1)
def lane (L n : Nat) := if L%2=n then Lane.dent else Lane.full

structure High (a c k m n L : Nat) (P : Board) : Prop where
  f : Ready a c P
  flag : n≤1
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  low : 2≤L
  up : L≤m-2
  last : ¬P (3*a+L)
  after : ∀ i, L<i → i≤k → P (3*a+i)
  dia : ∀ i, i<a → (P (2*a+i) ↔ (i≠k+m ∨ n=0))
  hi : ∀ i, 1≤i → i≤m → (P (3*a+(k+i)) ↔ (i≠m ∨ n=0))
  top : ∀ z, P z → 4*a≤z → 4*a+k+L<z ∧ z<5*a
  even : shortfall a P m%2=0

def final (a c k m L n : Nat) (P : Board) :=
  cut a c P (3*a+aim k m L n)

theorem High.legal (sz : Bounds a c k m) (h : High a c k m n L P) :
    P (3*a+aim k m L n) := by
  have :=h.low;have :=h.up;have :=sz.w;have :=sz.l
  unfold aim
  split
  · exact h.after _ (by omega) (by omega)
  exact (h.hi _ (by omega) (by omega)).mpr (by omega)

theorem High.lead (sz : Bounds a c k m) (h : High a c k m n L P) (u : i≤m) :
    final a c k m L n P (3*a+i) ↔ P (3*a+i) := by
  have :=h.low
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  unfold final cut D aim
  apply and_iff_left_of_imp
  intro; split <;> omega

theorem High.lastD (sz : Bounds a c k m) (h : High a c k m n L P) (u : i<a) :
    final a c k m L n P (2*a+i) ↔ i≠k+m ∨ n=0 := by
  have :=sz.sum
  rw [final,cut,h.dia _ u]
  exact and_iff_left (by unfold D;omega)

theorem High.lastH (sz : Bounds a c k m) (h : High a c k m n L P) (l : 1≤i) (u : i≤m) :
    final a c k m L n P (3*a+(k+i)) ↔ (i≠m ∨ n=0) ∧ (L%2=n ∨ i≠L+1) := by
  have :=sz.w;have :=sz.l;have :=sz.offset;have :=sz.sum
  rw [final,cut,h.hi _ l u]
  unfold D aim
  split <;> omega

theorem High.stop (sz : Bounds a c k m) (h : High a c k m n L P) :
    ∀ z, final a c k m L n P z → z<4*a := by
  have :=sz.l;have :=sz.sum;have :=sz.offset;have :=sz.w
  intro z g; by_cases u : z<4*a
  · exact u
  have :=h.low; have :=h.up
  have :=h.top z g.1 (by omega)
  have :=g.2;unfold D aim at this
  split at this <;> omega

theorem High.mid (sz : Bounds a c k m) (h : High a c k m n L P) :
    ∀ j, m<j → j≤k →
      (final a c k m L n P (3*a+j) ↔ (lane L n).atV m j) ∧ final a c k m L n P (2*a+j) := by
  have :=sz.l;have :=sz.offset;have :=sz.sum;have :=h.up;have :=h.low
  intro j l u
  refine ⟨?_,(h.lastD sz (by omega)).mpr (by omega)⟩
  rw [final,cut,and_iff_right (h.after _ (by omega) u)]
  unfold lane aim D
  split <;> simp only [Lane.atV] <;> first | omega | exact iff_true_intro (by omega)

end
end Screen.DuoPass.FifthHigh.ZeroRead
