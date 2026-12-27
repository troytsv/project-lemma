import GapPassLift
import DuoPassYPairsCount
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y
theorem copyPairs (s : Bounds a c k n) (p : Pairs a k n P) (d : same a P R) : Pairs a k n R := by
  have :=s.sum;have :=s.offset;have :=s.l
  refine ⟨?_,?_,?_⟩
  · intro j l u o
    rw [d _ (by omega), d _ (by omega)]
    exact p.lo j l u o
  · intro j l u o
    rw [d _ (by omega), d _ (by omega)]
    exact p.hi j l u o
  intro z l u
  exact (d _ (by omega)).mpr (p.mid z l u)

theorem copyPunched (p : Punched a k n P)
    (d : ∀ j, 3≤j → j≤a → (R (3*a+j) ↔ P (3*a+j))) : Punched a k n R := by
  obtain ⟨W,w,j,l,u,q,h⟩:=p
  exact ⟨W,w,j,l,u,q,fun z f g=>(d z f g).trans (h z f g)⟩

theorem copyCovers (s : Bounds a c k n) (p : Covers a k n P) (d : same a P R) : Covers a k n R := by
  have :=s.sum;have :=s.offset
  obtain ⟨i,l,r,p⟩:=p
  exact ⟨i,l,r,fun z h u=>(d _ (by omega)).mpr (p z h u)⟩

theorem clip : same a P (short a P) := fun _ u=>⟨fun p=>p.1,fun p=>⟨p,u⟩⟩

theorem crestV (s : Bounds a c k n) (b : NoY a c k n)
    (g : Room a c (3*a) P) (h : deck a k P) (q0 : P (3*a)) (q2 : ¬P (3*a+2))
    (mode : (Punched a k n P ∧ P (3*a+1)) ∨ (Pairs a k n P ∧ ¬P (3*a+1)))
    (x : Nat) (l : 3*a<x) (r : x≤4*a) (p : P x)
    (surv : ∃ i, 3≤i ∧ i≤n ∧ cut a c P x (4*a+k+i)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let W:=cut a c P x
  let T:=duo a c P x (3*a+(n+1))
  obtain ⟨i,il,iu,m⟩:=surv
  have fw : Room a c (3*a) W :=
    ⟨g.toReady.keep s.toSize (by omega),fun y c d=>⟨g.haveAt _ c d,by unfold D;omega⟩⟩
  have cv : Covers a k n W := ⟨i,il,iu,fun _ j t=>covered s fw m j t⟩
  have v : W (3*a+(n+1)):=covered s fw m (by omega) (by omega)
  have ft : Room a c (3*a) T:=CrestPass.kept s.toSize g (by omega) (by omega)
  have z0 : T (3*a):=⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩
  have z2 : ¬T (3*a+2):=fun p=>q2 p.1.1
  have top : ∀ z, T z → z≤4*a := by
    intro z w
    rcases h z w.1.1 with u|u
    · exact u
    exact False.elim (w.2 (by unfold D;omega))
  have drop (z) (zl : 3*a+3≤z) (zu : z<4*a+1) : T z ↔ W z ∧ z≠3*a+(n+1) :=
    and_congr_right fun _=>by unfold D;omega
  have dx (z) (zl : 3*a+3≤z) (zu : z<4*a+1) : W z ↔ P z ∧ z≠x :=
    and_congr_right fun _=>by unfold D;omega
  apply Answer.reject (y:=3*a+(n+1))
  refine ⟨p,v,?_⟩
  by_cases z1 : T (3*a+1)
  · have w:=mode.resolve_right (fun e=>e.2 z1.1.1)
    have xl : 3*a+3≤x := by
      have q:=z1.1.2
      unfold D at q
      have : x≠3*a+2 := by rintro rfl;exact q2 p
      omega
    refine twoParity s ft z0 z1 z2 top ?_ ?_
    · have e:=Punched.parity s w.1
      have d:=popDrop (P:=P) (Q:=W) xl (show x<4*a+1 by omega) p dx
      have t:=popDrop (P:=W) (Q:=T) (show 3*a+3≤3*a+(n+1) by omega) (by omega) v drop
      change pop T (3*a+3) (4*a+1)%2=1
      omega
    apply CrestPass.maxTwo (i:=n+1) (j:=n+1)
    intro z j u r
    apply Classical.byContradiction; intro b
    exact r ((drop _ (by omega) (by omega)).mpr ⟨covered s fw m (by omega) (by omega),by omega⟩)
  refine b.rough (P:=T) ft z0 z1 z2 top ?_ cv (fun z l u=>by rw [drop _ (by omega) (by omega)];exact and_congr_right fun _=>by omega)
  rcases mode with ⟨w,q⟩|⟨w,q⟩
  · have : x=3*a+1 := by
      apply Classical.byContradiction; intro ne
      exact z1 ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩
    apply copyPunched w
    intro z l u
    rw [dx _ (by omega) (by omega),and_iff_left (by omega)]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  have : 3≤j := by
    have h : j≠1:=by rintro rfl;exact q p
    have h' : j≠2:=by rintro rfl;exact q2 p
    omega
  refine ⟨P,w,j,this,by omega,p,?_⟩
  intro z l u
  rw [dx _ (by omega) (by omega)];exact and_congr_right fun _=>by omega

#print axioms crestV
end
end Screen.Coast.GapPass
