import CrestPassFifthClose
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Trio

theorem corner {g : Nat → Joint} (m : Nat) (u : g 1=behindH) (v : g 2=solid)
    (w : g 3=behindH) (d : g 4=first) (l : 1≤m)
    (h : ∀ j, 5≤j → j≤3+2*m → g j=solid) : inside g right m 200=1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m
      rw [inside,inside,u,v,w,d,h 5 (by omega) (by omega)]
      decide +kernel
    rw [inside,h _ (by omega) (by omega),h _ (by omega) (by omega),
      show stride solid solid 200=200 by decide +kernel]
    exact ih (by omega) fun j l h'=>h j l (by omega)

theorem cornerLoss (sz : Size a c k n) (e : n%2=0) (w : n+5≤k) (l : 10≤n)
    (f : Room a c (3*a) P) (cap : ∀ y, P y → y<4*a)
    (q : ∀ y, y<a → (P (3*a+y) ↔ y≠1 ∧ y≠3 ∧ y≠k+4)) : Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big
  have j : pop (hole a P) (n+1) (k+1)=0 := by
    apply pop0; intro t l u; rw [hole,q _ (by omega)];omega
  have g (t : Nat) (lo : 1≤t) (hi : t≤n) : joint a k P t =
      if t=1 ∨ t=3 then behindH else if t=4 then first else solid := by
    rw [joint,Nat.add_assoc (3*a) k,
      onB.mpr (f.haveAt (2*a+t) (by omega) (by omega)),onB.mpr (f.haveAt (2*a+k+t) (by omega) (by omega))]
    split
    · rw [offB.mpr (by rw [q _ (by omega)];omega : ¬P (3*a+t)),
        onB.mpr ((q _ (by omega)).mpr (by omega))];rfl
    rw [onB.mpr ((q _ (by omega)).mpr (by omega) : P (3*a+t))]
    split
    · rw [offB.mpr (by rw [q _ (by omega)];omega : ¬P (3*a+(k+t)))];rfl
    rw [onB.mpr ((q _ (by omega)).mpr (by omega))];rfl
  refine readBoard sz e (by omega) f ((q 0 (by omega)).mpr (by omega))
    (fun _ g=>Nat.le_of_lt (cap _ g)) (by omega) ?_
  intro m s z r _
  rw [j] at r
  simp [rim] at r
  subst s
  rw [offB.mpr (show ¬P (4*a) from fun z=>Nat.lt_irrefl _ (cap _ z)),header,
      g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega)]
  simp only [ite_eq_right (by omega : ¬(3+2*m+3=1 ∨ 3+2*m+3=3)),
    ite_eq_right (by omega : ¬(3+2*m+2=1 ∨ 3+2*m+2=3)),
    ite_eq_right (by omega : ¬(3+2*m+1=1 ∨ 3+2*m+1=3)),
    ite_eq_right (by omega : 3+2*m+3≠4),ite_eq_right (by omega : 3+2*m+2≠4),
    ite_eq_right (by omega : 3+2*m+1≠4),show openAt solid solid solid 7=200 by decide +kernel]
  refine corner m ?_ ?_ ?_ ?_ (by omega) ?_
  all_goals
    try intro t u v
    rw [g _ (by omega) (by omega)]
    repeat' first | rfl | omega | split

#print axioms cornerLoss
end Trio
end
end Current.Wide.Arch.CrestPass
