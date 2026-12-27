module

public import Lemma034.PanelSpare

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

namespace Net
variable (v : Net S m N D R)
include v

theorem short (e : Exposed S m N) (a : FirstBit S m) : ShortReplies S N := by
  intro x h n
  by_cases q : Atom S x
  · by_cases eq : x=m
    · subst x;exact m_loses v.rail (first_n a)
    by_cases t : trigger S m N x
    · exact v.low_opening t
    exact spare_opening v.rail e a q eq t
  exact v.high_opening ⟨h,q⟩ n

theorem original_second (e : Exposed S m N) (a : FirstBit S m) :
    ¬∃ x, starts S x := no_start v.rail (v.short e a)

theorem complete (e : Exposed S m N) (a : Losing S (apery S m) ∨ FirstBit S m) :
    (∃ x, starts S x) ↔ starts S m := by
  refine ⟨fun u => ?_,fun w => ⟨m,w⟩⟩
  rcases a with w|w
  · have t : Tail S N := fun i l =>
      (positive v.rail.g v.rail.g.basic (v.rail.early i (by omega))).1
    exact (Actual.opening v.rail.g t _).mpr ⟨v.rail.g.basic,w⟩
  exact False.elim (v.original_second e w u)

theorem simplify (e : Exposed S m N) (a : Losing S (apery S m) ∨ FirstBit S m)
    (u : N≤k) :
    (∃ x, starts S x) ↔ ¬can S k [m] := by
  have h : ∀ i, available S [m] i → i<N := by
    rw [after_one]
    exact fun _ s => (cleared v.rail.g v.rail.early).bd s
  have z : Tail S N := fun i l =>
    (positive v.rail.g v.rail.g.basic (v.rail.early i (by omega))).1
  have := splitAll N (available S [m])
  rw [v.complete e a,Actual.opening v.rail.g z,Win,and_iff_right v.rail.g.basic,
    Actual.result v.rail.g h (by omega : num N (available S [m])≤k),
    after_one,Classical.not_not]

theorem restrict (w : starts S x) (l : x<N) : x=m ∨ (Atom S x ∧ ¬trigger S m N x) := by
  have z : Tail S N := fun i a =>
    (positive v.rail.g v.rail.g.basic (v.rail.early i (by omega))).1
  obtain ⟨u,h⟩ := (Actual.opening v.rail.g z _).mp w
  have no : ¬Refutable S N x := by
    rintro ⟨i,f,c,_⟩
    exact losing_excludes h i f c
  by_cases b : Atom S x
  · exact .inr ⟨b,fun a => no (v.low_opening a)⟩
  exact False.elim (no (v.high_opening ⟨u,b⟩ l))

end Net

end Chomp.Fence
