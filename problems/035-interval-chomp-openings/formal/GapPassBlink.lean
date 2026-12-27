import GapPassRailRead
import GapPassLift
import ZeroPassNorth
import DuoPassYRise
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail

theorem blinkHead (b : Bool) (t : Nat) (u : t=15 ∨ t=16) (j : Joint) (v : j=solid ∨ j=behindH) :
    (openAt (if b then first else solid) solid j t,j.q,false) ∈ tags b false := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> cases b <;> decide +kernel

theorem blink (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (cap : ∀ z, P z → z≤4*a)
    (l : 4≤i) (o : i%2=0) (u : i<n)
    (q : ∀ x, 2≤x → x<k+n → (P (3*a+x) ↔ x≠n+1 ∧ x≠i))
    (w : P (4*a) ↔ ¬P (3*a+k+n)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h (z) (v:1≤z) (w:z<n) : P (3*a+k+z):=by
    rw [Nat.add_assoc];exact (q _ (by omega) (by omega)).mpr (by omega)
  have v : pop (CrestPass.hole a P) (n+1) (k+1)=1:=by
    refine popSingle (x:=n+1) (by omega) (by omega) (mt (q _ (by omega) (by omega)).mp (by omega)) ?_
    intro x l u p;unfold CrestPass.hole at p;rw [q _ (by omega) (by omega)] at p;omega
  refine readBoard s.toSize s.e (by omega) f q0 cap (by omega) ?_
  intro m t b d _
  rw [v] at d
  simp only [rim,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
  have e:t=15 ∨ t=16:=by omega
  have sig (z) (v:3≤z) (l:z<n): joint a k P z=pulse i 0 z:=by
    unfold pulse
    split
    · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
      exact ⟨mt (q _ (by omega) (by omega)).mp (by omega),f.haveAt _ (by omega) (by omega),
        h _ (by omega) l,f.haveAt _ (by omega) (by omega)⟩
    simp only [joint,solid,Joint.mk.injEq,onB]
    exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
      h _ (by omega) l,f.haveAt _ (by omega) (by omega)⟩
  refine cycle (j:=0) m l o (.inl rfl) (by omega) (fun _ u v=>sig _ u (by omega)) ?_ ?_ ?_
  · change joint a k P 2=solid
    simp only [joint,solid,Joint.mk.injEq,onB]
    exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
      h _ (by omega) (by omega),f.haveAt _ (by omega) (by omega)⟩
  · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    exact ⟨q1,f.haveAt _ (by omega) (by omega),h _ (by omega) (by omega),
      f.haveAt _ (by omega) (by omega)⟩
  have edge : joint a k P n=if ink P (4*a) then first else solid := by
    split <;> rename_i hyp <;> simp only [onB] at hyp
    · simp only [joint,first,Joint.mk.injEq,onB,offB]
      exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
        w.mp hyp,f.haveAt _ (by omega) (by omega)⟩
    simp only [joint,solid,Joint.mk.injEq,onB]
    exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
      Classical.byContradiction (mt w.mpr hyp),f.haveAt _ (by omega) (by omega)⟩
  rw [header,b,edge,sig _ (by omega) (by omega),sig _ (by omega) (by omega),
    show pulse i 0 (3+2*m+2)=solid by unfold pulse;rw [ite_eq_right (by omega)]]
  have y : left i (3+2*m)=(pulse i 0 (3+2*m+1)).q:=by
    unfold pulse left;split
    · change _=false;rw [decide_eq_false_iff_not];omega
    change _=true;rw [decide_eq_true_eq];omega
  rw [y]
  exact blinkHead _ _ e _ (by unfold pulse;split <;> simp)
#print axioms blink
end Rail
end
end Screen.Coast.GapPass
