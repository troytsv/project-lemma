import DuoPassJGateBasic
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}


def residual : List Nat := [195,196,200,215]

theorem throughPoint (j z : Nat) (s : Nat) (p : Joint)
    (u : p=solid ∨ p=behindH) (l : z≤j) (h : flows j z p s)
    (q : p=solid → z≠j) :
    stride p solid s ∈ residual := by
  have a : failStates.all (fun s=>[solid,behindH].all fun p=>
    if (s≠198 ∨ p=behindH) ∧ (s≠216 ∨ p=behindH) ∧ (s≠215 ∨ p=solid)
    then decide (stride p solid s∈residual) else true) = true := by decide +kernel
  have b : (s≠198 ∨ p=behindH) ∧ (s≠216 ∨ p=behindH) ∧ (s≠215 ∨ p=solid) := by
    constructor
    · by_cases w:s=198
      · exact .inr (h.2.2.1 w)
      exact .inl w
    refine ⟨?_,by by_cases d:s=215;exact .inr (h.2.2.2 d).1;exact .inl d⟩
    by_cases w:s=216
    · exact .inr (u.resolve_left (fun g=>q g (Nat.le_antisymm l (h.2.1 w))))
    exact .inl w
  have r:=List.all_eq_true.mp (List.all_eq_true.mp a _ h.1) p (by simpa using u)
  rw [ite_eq_left b] at r;exact of_decide_eq_true r

theorem rejectMixed (f : Nat → Joint) (i j : Nat) (l : 4≤i) (e : i%2=0) (u : i<j) (o : j%2=1)
    (b : f 1=behindH) (a : f i=solid) (r s : Nat)
    (w : ∀ y, 2≤y → y≤3+2*r → f y=solid ∨ f y=behindH)
    (h : ∀ y, j≤y → y≤3+2*r → (f y=solid ↔ y≠j))
    (d : ∀ y, i<y → y<j → y%2=1 → y<3+2*r → f y=f (y+1))
    (k : ∀ y, 2≤y → y<i → y%2=0 → y<3+2*r → f y=f (y+1))
    (v : if 3+2*r<i then s∈residual else flows j (3+2*r) (f (3+2*r)) s) :
    CrestRead.inside f ⟨true,true,false⟩ r s≠1 := by
  induction r generalizing s with
  | zero =>
    have u : residual.all (fun z=>[solid,behindH].all fun p=>decide
      (doneAt p p behindH ⟨true,true,false⟩ z≠1)) = true := by decide +kernel
    rw [ite_eq_left (by omega)] at v
    rw [CrestRead.inside,b,k 2 (by omega) (by omega) (by omega) (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp u _ v)
      _ (by simpa using w 3 (by omega) (by omega)))
  | succ r ih =>
    rw [CrestRead.inside]
    refine ih _ (fun y l t=>w _ l (by omega)) (fun y l t=>h _ l (by omega))
      (fun y l t a b=>d _ l t a (by omega)) (fun y l t a b=>k _ l t a (by omega)) ?_
    by_cases g : 3+2*(r+1)<i
    · have test : residual.all (fun s=>[solid,behindH].all fun p=>
        decide (stride p p s∈residual)) = true := by decide +kernel
      rw [ite_eq_left g] at v
      rw [ite_eq_left (by omega),k (3+2*r+1) (by omega) (by omega) (by omega) (by omega)]
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ v)
        _ (by simpa using w (3+2*r+2) (by omega) (by omega)))
    rw [ite_eq_right g] at v
    by_cases ix : 3+2*r<i
    · rw [ite_eq_left ix,show 3+2*r+1=i by omega,a]
      refine throughPoint j (3+2*(r+1)) s _ (w _ (by omega) (by omega)) (by omega) v ?_
      intro p t
      exact (h _ (by omega) (by omega)).mp p t
    rw [ite_eq_right ix]
    let F := fun y=>if y<i then solid else f y
    have vt : flows j (3+2*(r+1)) (F (3+2*(r+1))) s := by
      unfold F;rw [ite_eq_right g];exact v
    have p := carry j (3+2*(r+1)) F s (by omega) (by omega) (by omega) o
      (by intro y l t;unfold F;split;exact .inl rfl;exact w _ (by omega) t)
      (by intro y l t;unfold F;rw [ite_eq_right (by omega)];exact h y l t)
      (by
        intro y l t q b;unfold F
        by_cases r : y<i
        · rw [ite_eq_left r]
          by_cases z : y+1=i
          · rw [z,ite_eq_right (by omega),a]
          rw [ite_eq_left (by omega)]
        rw [ite_eq_right r,ite_eq_right (by omega)];exact d _ (by omega) t q b) vt
    rw [show 3+2*(r+1)-2=3+2*r by omega,show 3+2*(r+1)-1=3+2*r+1 by omega] at p
    unfold F at p
    rw [ite_eq_right ix,ite_eq_right g,ite_eq_right (by omega)] at p
    exact p
#print axioms rejectMixed

end
end Screen.DuoPass.Y.Jump

