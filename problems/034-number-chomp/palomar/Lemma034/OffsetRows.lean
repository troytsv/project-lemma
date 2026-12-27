module

public import Lemma034.OffsetTest

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

namespace Base
variable (w : Base S R m d h)
include w

theorem restTest (f : first R h x) (u : sideMoves S m l) (g : first R h p) :
    rest S m (m+x) l Fence.none (m+p) i ↔
    shift (2*m) (fun j => current R x (offsets m l) j ∧ ¬link R p j) i := by
  constructor
  · rintro ⟨⟨s,a,b,_⟩,c⟩
    obtain ⟨j,v,rfl⟩ := w.spills.mp s
    exact ⟨j,⟨⟨v,fun k => a ((w.compareLow (w.early f)).mpr k),(w.moveList v u).mp b⟩,
      fun k => c ((w.compareLow (w.early g)).mpr k)⟩,rfl⟩
  rintro ⟨j,⟨⟨v,a,b⟩,c⟩,rfl⟩
  exact ⟨⟨w.spills.mpr ⟨_,v,rfl⟩,fun k => a ((w.compareLow (w.early f)).mp k),
    (w.moveList v u).mpr b,id⟩,fun k => c ((w.compareLow (w.early g)).mp k)⟩

theorem window (u : first R h x) (v : current R x l i) : i<d+h := by
  apply Nat.lt_of_not_ge
  intro e
  have := u.2.2
  exact v.2.1 ⟨i-x,w.full _ (by omega),by omega⟩

theorem splitRest (a : first R h x) (u : sideMoves S m l) (b : first R h p) :
    num (d+h) (meet R x (offsets m l) p) +
      num (endAt m d h) (rest S m (m+x) l Fence.none (m+p)) =
      num (d+h) (current R x (offsets m l)) := by
  rw [shift_count (n:=2*m) (k:=d+h) (by unfold endAt; omega)
    (fun _ _ => w.restTest a u b) (fun _ k => w.window a k.1)]
  exact splitNum (d+h) (current R x (offsets m l)) (link R p)

theorem splitPairs {n : Nat} (j0 : R i) (a : ∀ j, j<n → first R h (f j))
    (b : ∀ j, j<n → first R h (v j)) :
    num n (diffAt S (fun j => m+f j) (fun j => m+v j) (2*m+i)) =
    num n (separates R f v i) := by
  apply counted
  intro j t
  unfold diffAt separates
  have l := w.atom (a j t).1 (w.early (a j t))
  have r := w.atom (b j t).1 (w.early (b j t))
  rw [w.moveLink j0 l,w.moveLink j0 r,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
end Base
end Chomp.Band
