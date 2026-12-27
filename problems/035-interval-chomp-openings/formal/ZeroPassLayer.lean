import ZeroPassStrike
import ZeroPassNorth
import CoastPassEarly
import CoastPassUniversal
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Layer (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  mid : ∀ j,m<j → j≤k → P (3*a+j)
  cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a
  h : pop (CrestPass.hole a P) 1 (a+1)%2=0
  ev : pop P (4*a+k+1) (5*a)%2=0

theorem Layer.above (s : Bounds a c k m) (h : Layer a c k m P) (d : 4*a<x) (p : P x) :
    ∃ y, cut a c P x y ∧ Layer a c k m (duo a c P x y) ∧
      (∀ z, z≤4*a → (duo a c P x y z ↔ P z)) := by
  have :=s.sum;have :=s.offset;have :=s.l
  obtain ⟨l,u⟩:=h.cap x p d
  obtain ⟨y,b,v,q,t⟩:=popOther l u p h.ev
  obtain ⟨e,_,a₁⟩:=Narrow.upperPair d u (by omega) v p q t.symm c
  refine ⟨y,⟨q,by unfold D;omega⟩,⟨holdDuo s h.f (by omega) (by omega),
    (e _ (by omega)).mpr h.q0,fun j l u=>(e _ (by omega)).mpr (h.mid _ l u),
    fun z p w=>h.cap _ p.1.1 w,?_,?_⟩,e⟩
  · rw [popEq (P:=CrestPass.hole a (duo a c P x y)) (l:=1) (r:=a+1) (Q:=CrestPass.hole a P) (fun i _ t=>not_congr (e _ (by omega)))]
    exact h.h
  have :=a₁ (4*a+k+1) (5*a) l u b v (by omega);have :=h.ev;omega

theorem Layer.table (s : Bounds a c k m) (h : Layer a c k m P)
    (l : 3*a<x) (u : x≤4*a)
    (r : (x≠3*a+1 ∧ P (3*a+1)) ∨ (x<4*a-1 ∧ (P (4*a) ↔ P (3*a+(k+m))))) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨p,g⟩
  obtain ⟨j,v,w,d⟩ : ∃ j,m<j ∧ j≤m+2 ∧ x≠3*a+j :=
    ⟨if x=3*a+(m+1) then m+2 else m+1,by split <;> omega⟩
  let y :=3*a+j
  have y₁ : 3*a<y := by unfold y;omega
  have y₂ : y<4*a-1 := by unfold y;omega
  have q : P y:= h.mid _ v (by omega)
  let R :=duo a c P x y
  have low : R (3*a) := ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have stop (z) (b : R z) : z≤4*a := by
    apply Nat.le_of_not_gt;intro t
    have :=h.cap _ b.1.1 t
    exact b.2 (by unfold D y;omega)
  have same : R (3*a+1) ∨ (R (4*a) ↔ R (3*a+k+m)) := by
    rcases r with r|⟨r,e⟩
    · exact .inl ⟨⟨r.2,by have :=r.1;unfold D;omega⟩,by unfold D y;omega⟩
    right;unfold R;rw [duo_eq,duo_eq,Nat.add_assoc,propext e]
    exact and_congr_right fun _=>by unfold Gone D;omega
  obtain ⟨t,g₁,g₂,g₃⟩ : ∃ t,m+2<t ∧ t≤k ∧ x≠3*a+t :=
    ⟨if x=3*a+k then k-1 else k,by split <;> omega⟩
  have v₁ : R (3*a+t) := ⟨⟨h.mid _ (by omega) g₂,by unfold D;omega⟩,by unfold D y;omega⟩
  have ans:=Narrow.bareAny s (holdDuo s h.f (by omega) (by omega)) low stop same
    (Narrow.two l u y₁ (by omega) p q d h.h c) ⟨t,by omega,g₂,v₁⟩
  exact (Interval.recursion.mp g).2 ⟨y,⟨q,by unfold D y;omega⟩,ans⟩

#print axioms Layer.table

end
end Screen.DuoPass.FifthHigh.ZeroRead
