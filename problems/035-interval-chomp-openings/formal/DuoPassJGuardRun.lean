import DuoPassJDefs
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def failStates := [193,194,195,196,198,200,215,216]

def flows (j z : Nat) (b : Joint) (s : Nat) :=
  s ∈ failStates ∧ (s=216 → j≤z) ∧ (s=198 → b=behindH) ∧ (s=215 → b=solid ∧ z<j)

theorem carry (j z : Nat) (f : Nat → Joint) (s : Nat)
    (u : 5≤z) (e : z%2=1) (_l : 3≤j) (o : j%2=1)
    (w : ∀ y, 3≤y → y≤z → f y=solid ∨ f y=behindH)
    (h : ∀ y, j≤y → y≤z → (f y=solid ↔ y≠j))
    (d : ∀ y, 3≤y → y<j → y%2=1 → y<z → f y=f (y+1))
    (v : flows j z (f z) s) :
    flows j (z-2) (f (z-2)) (stride (f z) (f (z-1)) s) := by
  have c : f (z-1)=behindH → f (z-2)=behindH := by
    intro b
    have t : z-1<j := by
      apply Nat.lt_of_not_ge;intro x
      have := (h _ x (by omega)).mpr (by omega)
      rw [b] at this; contradiction
    rw [d _ (by omega) (by omega) (by omega) (by omega),show z-2+1=z-1 by omega,b]
  obtain ⟨b,p,q,t⟩:=v
  by_cases a : s=216
  · subst s
    have t := p rfl
    by_cases y : j=z
    · have u' := (w z (by omega) (by omega)).resolve_left (fun d => (h _ t (by omega)).mp d y.symm)
      rw [u'];rcases w (z-1) (by omega) (by omega) with r|r <;> rw [r]
      · rw [show stride behindH solid 216=195 by decide +kernel]
        exact ⟨by decide,by omega,by omega,by omega⟩
      rw [show stride behindH behindH 216=196 by decide +kernel]
      exact ⟨by decide,by omega,by omega,by omega⟩
    rw [(h z t (by omega)).mpr (by omega),(h (z-1) (by omega) (by omega)).mpr (by omega),
      show stride solid solid 216=216 by decide +kernel]
    exact ⟨b,by omega,by omega,by omega⟩
  have good : [193,194,195,196,198,200,215].all (fun s=>
      [solid,behindH].all fun p=>[solid,behindH].all fun q=>
      if (s≠198 ∨ p=behindH) ∧ (s≠215 ∨ p=solid) then
        decide (stride p q s ∈ failStates ∧ stride p q s≠216 ∧
          (stride p q s=198 → q=behindH) ∧ (stride p q s=215 → q=solid))
      else true) = true := by decide +kernel
  have z' : s∈[193,194,195,196,198,200,215] := by simp [failStates] at b; simp;omega
  have v (y) (l : 3≤y) (t : y≤z) : f y∈[solid,behindH] := by simpa using w _ l t
  have m := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp good _ z')
    _ (v z (by omega) (by omega))) _ (v (z-1) (by omega) (by omega))
  have a1 : s≠198 ∨ f z=behindH := by by_cases g:s=198;exact .inr (q g);exact .inl g
  have a2 : s≠215 ∨ f z=solid := by by_cases g:s=215;exact .inr (t g).1;exact .inl g
  rw [ite_eq_left (And.intro a1 a2)] at m
  obtain ⟨x,y,y1,t'⟩:=of_decide_eq_true m
  refine ⟨x,fun b=>False.elim (y b),fun b=>c (y1 b),?_⟩
  intro e'
  have v' := t' e'
  have prior : s=198 ∨ s=215 := by
    simp [failStates] at b
    have test : [193,194,195,196,200].all (fun x=>[solid,behindH].all fun y=>decide (stride y solid x≠215)) = true := by decide +kernel
    rw [v'] at e'
    apply Classical.byContradiction;intro r
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test s (by simp;omega)) (f z) (by simpa using w _ (by omega) (by omega)))) e'
  have g : z-2<j := by
    rcases prior with a|a
    · have i := q a; by_cases b : z≤j
      · omega
      have k := (h z (by omega) (by omega)).mpr (by omega);rw [i] at k; contradiction
    have := (t a).2; omega
  refine ⟨?_,g⟩
  rw [d _ (by omega) g (by omega) (by omega),show z-2+1=z-1 by omega,v']

theorem reject (f : Nat → Joint) (j : Nat) (l : 3≤j) (o : j%2=1)
    (b : f 1=behindH) (a : f 2=solid) (r s : Nat)
    (w : ∀ y, 3≤y → y≤3+2*r → f y=solid ∨ f y=behindH)
    (h : ∀ y, j≤y → y≤3+2*r → (f y=solid ↔ y≠j))
    (d : ∀ y, 3≤y → y<j → y%2=1 → y<3+2*r → f y=f (y+1))
    (v : flows j (3+2*r) (f (3+2*r)) s) :
    CrestRead.inside f ⟨true,true,false⟩ r s≠1 := by
  induction r generalizing s with
  | zero =>
    have u : failStates.all (fun z=>[solid,behindH].all fun p=>decide
      (doneAt p solid behindH ⟨true,true,false⟩ z≠1)) = true := by decide +kernel
    rw [CrestRead.inside,a,b]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp u _ v.1)
      _ (by simpa using w 3 (by omega) (by omega)))
  | succ r ih =>
    rw [CrestRead.inside]
    refine ih _ (fun y l t=>w _ l (by omega)) (fun y l t=>h _ l (by omega))
      (fun y l t a b=>d _ l t a (by omega)) ?_
    have q := carry j (3+2*(r+1)) f s (by omega) (by omega) l o w h d v
    rw [show 3+2*(r+1)-2=3+2*r by omega,show 3+2*(r+1)-1=3+2*r+1 by omega] at q
    exact q

#print axioms reject

end
end Screen.DuoPass.Y.Jump

