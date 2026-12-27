import CoastPassTrace
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem counter (sz : Bounds a c k n) (f : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : P (3*a+1)) (l : 2≤t) (u : t<n)
    (p : (y=t+1 ∧ pop P (3*a+1) (3*a+t)%2=1) ∨
      (y+1=t ∧ pop P (3*a+1) (3*a+t)%2=0)) :
    Answer a c P (2*a+t) (2*a+k+y) := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  refine CrestRead.start sz.toSize sz.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z w;unfold D;omega) ?_
  intro r m h e
  let R := duo a c P (2*a+t) (2*a+k+y)
  have gd (v) (w : v<a) : R (2*a+v) ↔ v≠t ∧ v≠k+y := by
    unfold R duo cut D
    simp only [f.haveAt (2*a+v) (by omega) (by omega),true_and];omega
  have gq (v) (w : v<a) : R (3*a+v) ↔ P (3*a+v) ∧ v<t := by
    unfold R duo cut D
    constructor
    · rintro ⟨⟨v,b⟩,d⟩;exact ⟨v,by omega⟩
    rintro ⟨z,b⟩;exact ⟨⟨z,by omega⟩,by omega⟩
  have tp : tip a R=Profile.right := by
    simp only [tip,Profile.right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    refine ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr ⟨q0,by omega⟩,?_⟩
    intro p;exact p.2 (by unfold D;omega)
  have z : ∀ d, n<d → d≤n+(1+2*r) → Profile.slot a R d=lit := by
    intro d d₁ d₂
    rw [slotLit,gd _ (by omega),gq _ (by omega)]
    exact ⟨fun p=>by have :=p.2;omega,by omega⟩
  have b (j) (v : 1≤j) (w : j≤n) : joint a k R j=col a t y P j := by
    simp only [joint,col,Joint.mk.injEq, Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨?_,?_,?_,?_⟩
    · by_cases g : j<t
      · rw [ite_eq_left g]
        by_cases l : P (3*a+j)
        · rw [onB.mpr l,onB.mpr ((gq j (by omega)).mpr ⟨l,g⟩)]
        rw [offB.mpr l,offB.mpr (fun h=>l ((gq j (by omega)).mp h).1)]
      rw [ite_eq_right g, offB, gq _ (by omega)]
      exact fun h=>g h.2
    · by_cases g : j=t
      · rw [decide_eq_false (by omega : ¬j≠t),offB,gd _ (by omega)];omega
      rw [decide_eq_true g,onB,gd _ (by omega)];omega
    · rw [offB,gq _ (by omega)];rintro ⟨_,_⟩;omega
    by_cases g : j=y
    · rw [decide_eq_false (by omega : ¬j≠y),offB,gd _ (by omega)];omega
    rw [decide_eq_true g,onB,gd _ (by omega)];omega
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (Profile.slot a R) r 3))=1
  rw [tp,normal r z]
  refine join _ _ (trace a t y P) ?_ ?_ ?_ ?_
  · rw [b 1 (by omega) (by omega)]
    have v : y≠1 := by
      intro g
      have h : pop P (3*a+1) (3*a+t)=1 := by
        rw [popfull]
        · omega
        intro z s u;rw [show z=3*a+1 by omega];exact q1
      omega
    unfold col
    rw [ite_eq_left (by omega),onB.mpr q1,decide_eq_true (by omega : 1≠t),decide_eq_true (by omega : 1≠y)]
    rfl
  · unfold trace
    rw [ite_eq_left (by omega),pop0 (by intro j s w;omega)]
  · unfold trace
    repeat' split
    all_goals omega
  intro i v
  rw [b _ (by omega) (by omega)]
  exact tick p

#print axioms counter
end
end Screen.Coast.Narrow
