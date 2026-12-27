import CrestPassABoard
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline
variable {g : Nat → Joint}
def single (x t : Nat) := if t=1 ∨ t=x then behindH else solid

theorem finalEven (m : Nat)
    (row : ∀ j, 1≤j → j≤3+2*m → g j=single x j)
    (hi : 3+2*m<x) :
    inside g right m 197=1 := by
  apply constant (v:=solid) (w:=behindH) (by decide +kernel) (by decide +kernel)
  · rw [row 1 (by omega) (by omega)]; simp [single]
  intro j l u
  rw [row j (by omega) u,single,ite_eq_right (by omega)]

theorem readEven (m : Nat)
    (row : ∀ j, 1≤j → j≤3+2*m → g j=single x j)
    (l : 2≤x) (hi : x≤3+2*m) (ev : x%2=0) :
    inside g right m 216=1 := by
  induction m with
  | zero =>
    rw [inside,row 3 (by omega) (by omega),row 2 (by omega) (by omega),
      row 1 (by omega) (by omega),show x=2 by omega]
    decide +kernel
  | succ m ih =>
    rw [inside,row _ (by omega) (by omega),row _ (by omega) (by omega),
      single,ite_eq_right (by omega),single]
    split
    · rw [show stride solid behindH 216=197 by decide +kernel]
      exact finalEven m (x:=x) (fun j l h=>row j l (by omega)) (by omega)
    rw [show stride solid solid 216=216 by decide +kernel]
    exact ih (fun j l h=>row j l (by omega)) (by omega)

theorem even (sz : Size a c k n) (ev : n%2=0) (w : n+5≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ y, P y → y<4*a) (missing : hole a P (n+1))
    (link : P (3*a+n) ↔ P (3*a+(n-1)))
    (l : 2≤x) (h : x<n-1) (e : x%2=0)
    (lo : ∀ t, 1≤t → t<n-1 → (P (3*a+t) ↔ t≠1 ∧ t≠x))
    (hi : ∀ t, n+2≤t → t≤k+n → P (3*a+t)) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.big; have :=sz.offset
  have full (u) (g : u≤k+n+1) : pop (hole a P) (n+2) u=0 :=
    pop0 (fun t a b v=>v (hi t a (by omega)))
  have one : pop (hole a P) 2 (n-1)=1 := by
    apply popSingle l h
    · intro p;have :=(lo x (by omega) h).mp p;omega
    intro t a b v
    exact Classical.byContradiction fun g=>v ((lo t (by omega) b).mpr (by omega))
  refine read sz ev w f q0 cap missing link (by rw [total,one,full _ (by omega)];decide) ?_
  rintro m s rfl z _ _
  rw [full _ (by omega)] at z
  have pick : s=16 := by simp [bound] at z; exact z
  subst s
  have row (t) (l : 1≤t) (u : t<3+2*m+2) : joint a k P t=single x t := by
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+t) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+t) (by omega) (by omega)),
      onB.mpr (show P (3*a+k+t) by rw [Nat.add_assoc];apply hi <;>omega)]
    unfold single
    split
    · rw [offB.mpr (show ¬P (3*a+t) by rw [lo t l (by omega)];omega)];rfl
    rw [onB.mpr ((lo t l (by omega)).mpr (by omega))];rfl
  have same (t) (l : 1≤t) (u : t≤3+2*m+3) :
      joint a k P t=⟨ink P (3*a+t),true,true,true⟩ := by
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+t) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+t) (by omega) (by omega)),
      onB.mpr (show P (3*a+k+t) by rw [Nat.add_assoc];apply hi <;>omega)]
  have he : ink P (3*a+(3+2*m+3)) = ink P (3*a+(3+2*m+2)) :=
    Bool.eq_iff_iff.mpr (by rw [onB,onB]; exact link)
  rw [header,same _ (by omega) (by omega),same (3+2*m+2) (by omega) (by omega),he,
    row _ (by omega) (by omega),single]
  split
  · cases ink P (3*a+(3+2*m+2)) <;>
      exact finalEven m (x:=x) (fun j l h=>row j l (by omega)) (by omega)
  cases ink P (3*a+(3+2*m+2)) <;>
    exact readEven m (x:=x) (fun j l h=>row j l (by omega)) l (by omega) e
#print axioms even
end Incline
end
end Current.Wide.Arch.CrestPass
