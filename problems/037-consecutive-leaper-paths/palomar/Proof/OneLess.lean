module

public import Proof.SealedRow
public import Proof.HallBox

@[expose] public section

namespace Thin.Loss.Board
open Fold
variable {r a : Int} (B : Board r 1 a)
include B

theorem outRow (e : r%2=1) (col : a=0 ∨ a=1) : False := by
  have := B.hr
  let k := if a=0 then (0:Int) else r
  let b := 1-a
  have b1 : (k=0 ∧ b=1) ∨ (k=r ∧ b=0) := by unfold k b;split <;> omega
  have be : b=1-a := rfl
  have h : ∀ x, rect b 1 r (r-1) x → inked r 1 x := by
    intro x w;unfold rect at w;unfold inked;omega
  apply hallBox b 1 r (r-1) b 1 (r-1) r B.mark B.aux
    (by omega) (by omega) (by omega) (by omega) (Int.mul_comm _ _)
  · exact fun _ _ x y => B.mi (B.dark (h _ x)) (B.dark (h _ y))
  intro p g s
  obtain ⟨q,w,z⟩ := B.signal p (h _ g) s
  have c := B.travel w (h _ g)
  unfold rect at g
  have no : q.1≠level r k := by
    intro u
    have q' : q=(level r k,q.2) := Prod.ext u rfl
    have link : B.chosen p (level r k,q.2) := by rwa [← q']
    have := B.stalled (k:=k) (j:=q.2) (by omega) (by omega) (by omega) (by omega) (by unfold b at b1;omega) link
    omega
  exact ⟨q,by unfold level at no;unfold rect;omega,z⟩

theorem outCol (e : r%2=0) (col : a=0 ∨ a=1) : False := by
  have := B.hr
  have h : ∀ x, rect 1 (a+1) (r-1) (r-2) x → inked r 1 x := by
    intro x w;unfold rect at w;unfold inked;omega
  apply hallBox 1 (a+1) (r-1) (r-2) 1 (a+1) (r-2) (r-1) B.mark B.aux
    (by omega) (by omega) (by omega) (by omega) (Int.mul_comm _ _)
  · exact fun _ _ x y => B.mi (B.dark (h _ x)) (B.dark (h _ y))
  intro p g s
  obtain ⟨q,w,z⟩ := B.signal p (h _ g) s
  have c := B.travel w (h _ g)
  unfold rect at g
  have no (k : Int) (ex : k=0 ∨ k=r) : q.1≠level r k := by
    intro u
    have q' : q=(level r k,q.2) := Prod.ext u rfl
    have link : B.chosen p (level r k,q.2) := by rwa [← q']
    have := B.stalled (j:=q.2) ex (by omega) (by omega) (by omega) (by omega) link
    omega
  have top := no 0 (.inl rfl)
  have bot := no r (.inr rfl)
  exact ⟨q,by unfold level at top bot;unfold rect;omega,z⟩

theorem loss_one : False := by
  have c := B.ha
  by_cases e : r%2=0
  · exact B.outCol e (by omega)
  exact B.outRow (by omega) (by omega)

end Thin.Loss.Board
