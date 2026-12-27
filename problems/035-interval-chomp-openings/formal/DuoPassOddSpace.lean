import CoastPassIslandFinal
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Tides
open Islands Screen.DuoPass.FifthHigh
variable {l u r' : Nat}

structure Rough (a c k n : Nat) (P : Board) : Prop extends Core a c k n P where
  headX : ∃ i, 2≤i ∧ i≤n ∧ i%2=1 ∧ P (4*a+i) ∧ ∀ r, 2≤r → r<i → ¬P (4*a+r)
  left : pop P (4*a+2) (4*a+n+1)%2=1
  right : pop P (4*a+k+1) (5*a)%2=1

theorem Rough.q2 (sz : Bounds a c k n) (h : Rough a c k n P) : P (3*a+2) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨i,l,u,e,q,_⟩:=h.headX
  exact down sz h.f q (by omega) (by unfold D;omega)

theorem Rough.mid (sz : Bounds a c k n) (h : Rough a c k n P) (i : Nat) (l : n<i) (u : i≤k) :
    P (3*a+i) := by
  obtain ⟨y,b,t,p⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by have :=h.right;omega)
  exact h.fill sz p b t i l u

theorem Rough.gap3 (sz : Bounds a c k n) (h : Rough a c k n P) :
    ∃ i, 3≤i ∧ i≤n ∧ ¬P (3*a+i) := by
  obtain ⟨i,l,u,p⟩:=h.gap
  have : i≠2 := fun t=>p (t ▸ h.q2 sz)
  exact ⟨i,by omega,u,p⟩

theorem Rough.vacant (sz : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (il : 2≤i) (iu : i≤n) (ie : i%2=1) (ip : P (4*a+i))
    (t : Nat) (l : 1≤t) (u : t≤n) (p : P (4*a+k+t))
    (m : t<n → (P (4*a) ↔ P (3*a+k+n))) :
    ∃ r, place a k n t i r ∧ P (3*a+r) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have z:=h.floorY sz p (by omega) (by omega)
  let F:=CrestPass.hole a P
  have f : pop F 1 (i+1)=0 := by
    apply pop0;intro r l u q
    exact q (down sz h.f ip (by omega) (by unfold D;omega))
  have it : i<t := by
    obtain ⟨z,b,d,m⟩:=h.gap
    by_cases a' : z≤i
    · exact False.elim (m (down sz h.f ip (by omega) (by unfold D;omega)))
    exact Nat.lt_of_not_ge (fun g=>m (down sz h.f p (by omega) (by unfold D;omega)))
  apply Classical.byContradiction;intro v
  have free (x) (b : place a k n t i x) : F x := fun p=>v ⟨x,b,p⟩
  have g : pop F (i+1) t=t-(i+1) := by
    apply popfull;intro r b q;exact free _ (by unfold place;omega)
  have e : pop F t (k+t+1)=0 := by
    apply pop0;intro r b q v;exact v (down sz h.f p (by omega) (by unfold D;omega))
  change pop F 1 (a+1)%2=0 at d
  rw [Rim.popAdd _ (by omega : 1≤i+1) (by omega),f,
      Rim.popAdd _ (by omega : i+1≤t) (by omega),g,
      Rim.popAdd _ (by omega : t≤k+t+1) (by omega),e] at d
  by_cases p' : t=n
  · rw [popfull (by intro r b q;exact free _ (by unfold place;omega))] at d
    omega
  have par : bit F (k+n)=bit F a := by
    have eq : F (k+n) ↔ F a := by
      unfold F CrestPass.hole
      rw [show 3*a+a=4*a by omega,←Nat.add_assoc,m (by omega)]
    unfold bit;rw [propext eq]
  rw [Rim.popAdd _ (by omega : k+t+1≤k+n) (by omega),
    popfull (r:=k+n) (by intro r b q;exact free _ (by unfold place;omega)),
    grow _ (by omega), show pop F (k+n) a=bit F (k+n) by
      rw [show a=k+n+1 by omega]
      rw [grow _ (by omega),pop0 (by intro z u v;omega),Nat.zero_add],
    par] at d
  omega

#print axioms Rough.vacant

end Tides
end
end Screen.Coast.Narrow
