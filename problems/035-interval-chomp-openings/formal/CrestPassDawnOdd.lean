import CrestPassDawnFail
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem loneOdd (sz : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ t, P t → t<4*a) (low : hs a P%2=0)
    (l : 3≤i) (t : i≤m) (e : i%2=1)
    (after : ∀ j, i<j → j<a → (P (3*a+j) ↔ j≠k+i))
    (hh : ∀ j, 1≤j → j<i → P (3*a+(k+j))) 
    (first : ∃ j, 2≤j ∧ j%2=0 ∧ P (3*a+j) ∧ ∀ t, 1≤t → t<j → ¬P (3*a+t)) :
    ¬Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.w;have :=sz.l;have :=sz.e
  have v : pop (CrestPass.hole a P) (m+1) (k+1)=0 := by
    apply pop0;intro j lo hi p;exact p ((after j (by omega) (by omega)).mpr (by omega))
  obtain ⟨j,j₀,j₁,j₂,j₃⟩:=first
  have j₄ : j<i := by
    apply Nat.lt_of_not_ge;intro u
    unfold hs at low
    rw [grow _ (by omega),bit1 (show CrestPass.hole a P a by
        rw [CrestPass.hole,show 3*a+a=4*a by omega];exact fun p=>Nat.lt_irrefl _ (cap _ p)),
      Rim.popAdd _ (j:=i+1) (by omega) (by omega),
      popfull (by intro x l u;exact j₃ _ l (by omega)),
      popSingle (x:=k+i) (by omega) (by omega)
        (by unfold CrestPass.hole;rw [after _ (by omega) (by omega)];omega)
        (by intro x l u p;rw [CrestPass.hole,after _ (by omega) u] at p;omega)] at low
    omega
  refine readFail sz.toSize sz.e (by omega) f q0 (fun _ p=>Nat.le_of_lt (cap _ p)) (by omega) ?_
  intro n s eq z g
  rw [v] at z;simp [rim] at z;subst s
  have full (j) (w : i<j) (r : j≤m) : joint a k P j = solid := by
    rw [joint,Nat.add_assoc (3*a) k,onB.mpr ((after j w (by omega)).mpr (by omega)),
      onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr ((after (k+j) (by omega) (by omega)).mpr (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))];rfl
  have a' : (joint a k P i).h=false := by
    apply offB.mpr;rw [Nat.add_assoc,after _ (by omega) (by omega)];omega
  have h (j) (l : 1≤j) (u : j<i) : joint a k P j ∈ restricted true :=
    qOn (g _ l (by omega)) (onB.mpr (by rw [Nat.add_assoc];exact hh _ l u))
  have d : rem a k P i%2=0 := by
    unfold hs at low
    rw [grow _ (by omega),bit1 (show CrestPass.hole a P a by
        rw [CrestPass.hole,show 3*a+a=4*a by omega];exact fun p=>Nat.lt_irrefl _ (cap _ p)),
      Rim.popAdd _ (j:=k+i+1) (by omega) (by omega),
      pop0 (l:=k+i+1) (by intro y l u p;exact p ((after _ (by omega) u).mpr (by omega))),
      Rim.popAdd _ (j:=k+1) (by omega) (by omega),
      Rim.popAdd _ (j:=i+1) (by omega) (by omega),
      pop0 (l:=i+1) (by intro y l u p;exact p ((after _ (by omega) (by omega)).mpr (by omega))),
      Rim.popAdd _ (j:=2) (by omega) (by omega),grow _ (by omega : 1≤1),
      pop0 (by intro y l u;omega)] at low
    unfold rem Trio.left CrestPass.remains;rw [joint];simp only [spaceInk];omega
  have a'' : joint a k P i ∈ picks true := by
    have a':=a'
    have w:=g i (by omega) t
    simp [glyphs] at w
    rcases w with w|w|w|w <;> rw [w] at a' ⊢ <;> first | contradiction | decide
  have p : (joint a k P j).q=true:=onB.mpr j₂
  have w (x) (l : 1≤x) (u : x<j) : (joint a k P x).q=false:=offB.mpr (j₃ _ l u)
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header,
    full _ (by omega) (by omega)]
  by_cases r : i=3+2*n+2
  · subst i
    rw [show openAt solid (joint a k P (3+2*n+2)) (joint a k P (3+2*n+1)) 7 =
         stride (joint a k P (3+2*n+2)) (joint a k P (3+2*n+1)) 200 by
      have y:=h (3+2*n+1) (by omega) (by omega)
      simp [picks,restricted] at a'' y
      rcases a'' with r|r <;> rcases y with t|t <;> rw [r,t] <;> decide +kernel]
    rw [show 3+2*n+2=3+2*n+1+1 by omega,add _ _ _ (by omega)] at d
    have o:=lineStep (d:=true) (x:=rem a k P (3+2*n)) (s:=200)
      (p:=joint a k P (3+2*n+2)) (q:=joint a k P (3+2*n+1))
      (by rw [d];decide) a'' (h _ (by omega) (by omega))
    by_cases e : j=3+2*n+1
    · rw [e] at p
      have z:=o.2 p
      change CrestRead.inside (joint a k P) Profile.right n _ = 0
      rw [voidRead n (by omega) (fun x l u=>behind (h _ l (by omega)) (w _ l (by omega))),
        ite_eq_right (by omega)]
    exact lineRead n j₀ (by omega) j₁ p w (fun x l u=>h _ l (by omega)) (h _ (by omega) (by omega)) o.1
  rw [full _ (by omega) (by omega),full _ (by omega) (by omega),
    show openAt solid solid solid 7=200 by decide +kernel]
  exact lineWalk n j₀ j₄ j₁ (by omega) e p w h a'' (fun j l u=>full _ l (by omega)) d

#print axioms loneOdd
end Dawn

end
end Screen.DuoPass.FifthHigh
