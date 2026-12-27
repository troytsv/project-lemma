import CrestPassSingleCore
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
namespace Single
variable {j n t z : Nat} {f : Nat → Joint} {w : Bool} {F : Nat → Nat}

variable (s : Bounds a c k m) (f0 : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : ¬P (3*a+1)) (fill : ∀ j, 2≤j → j≤k+2 → P (3*a+j))
    (d : hs a P%2=1) (lo : 2≤t) (hi : t≤m)
    (present : P (4*a+k+t)) (cap : ∀ z, P z → 4*a<z → z=4*a+k+t)
include s f0 q0 q1 fill d lo hi cap

theorem corner (b : P (4*a)) (g : ¬P (3*a+(k+m)))
    (prev : w=true ∨ P (3*a+(k+(m-1)))) (turn : w=true → t=2) :
    ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  let y:=if w then 2 else m+1
  have yy : (w=true ∧ y=2 ∧ t=2) ∨ (w=false ∧ y=m+1):=by
    unfold y;cases w <;> simp_all
  let R:=cut a c P (3*a+y)
  have p:=fill y (by omega) (by omega)
  have v (j) (u : j<a) : R (2*a+j) := ⟨f0.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  have q (j) (l : j≤k+2) : R (3*a+j) ↔ j≠1 ∧ j≠y := by
    unfold R cut;constructor
    · rintro ⟨p,r⟩;have q : j≠1:=by rintro rfl;exact q1 p
      unfold D at r;omega
    rintro ⟨b,r⟩;refine ⟨?_,by unfold D;omega⟩
    by_cases e : j=0
    · subst j;exact q0
    exact fill j (by omega) l
  have u (j) (l : j≤m) : R (3*a+k+j) ↔ P (3*a+(k+j)) := by
    unfold R cut;rw [Nat.add_assoc];exact and_iff_left (by unfold D;omega)
  have tipR : Profile.tip a R=⟨true,true,true⟩ := by
    simp only [Profile.tip,Tip.mk.injEq,onB]
    exact ⟨⟨f0.haveAt _ (by omega) (by omega),by unfold D;omega⟩,⟨q0,by unfold D;omega⟩,b,by unfold D;omega⟩
  intro l
  apply (Interval.recursion.mp l).2
  refine ⟨_,p,show Loss a c off R from ?_⟩
  obtain ⟨i,rk⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,nm⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify rk nm) (f0.toReady.keep s.toSize (by omega)) ?_).mp
    (calculate.mpr ?_)
  · intro z r;apply Nat.le_of_not_gt;intro e;have :=cap z r.1 e;exact r.2 (by unfold D;omega)
  have out : Lake.Line a k m (start w) R := by
    cases w
    · have ye : y=m+1:=rfl
      refine Lake.sideLine s ?_ ?_
      · rw [slotLit,q _ (by omega)];exact ⟨by omega,v _ (by omega)⟩
      intro j l b;rw [slotBoth,q _ (by omega)];exact ⟨by omega,v _ (by omega)⟩
    have ye : y=2:=rfl
    refine Lake.rightLine s ?_
    intro j l b;rw [slotBoth,q _ (by omega)];exact ⟨by omega,v _ (by omega)⟩
  rw [tipR,out _ rk]
  let L:=fun j=>ink P (3*a+(k+j))
  let F:=fun j=>pop (CrestPass.hole a P) (k+1) (k+j+1)
  have base : F 2=0:=pop0 (by intro j l u p;exact p (fill j (by omega) (by omega)))
  have step (j) (_l : 2≤j) (_u : j<m) : F (j+1)=F j+space (L (j+1)) := by
    unfold F L;rw [grow _ (by omega),spaceInk,Nat.add_assoc k j]
  have e : F m%2=0 := by
    unfold hs at d
    rw [grow _ (by omega),bit0 (show ¬CrestPass.hole a P a by
      intro v;exact v (by rw [show 3*a+a=4*a by omega];exact b)),
      Rim.popAdd _ (j:=k+1) (by omega) (by omega),popSingle (x:=1) (by omega) (by omega) q1
       (by intro z l u p;exact Classical.byContradiction fun h=>p (fill z (by omega) (by omega)))] at d
    unfold F;rw [show k+m+1=a by omega];omega
  refine lineIn (f:=joint a k R) (L:=L) n ?_ ?_ ?_ base (fun j l u=>step _ l (by omega))
    (by rwa [nm]) (by rw [nm];exact offB.mpr g) ?_
  · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),u _ (by omega),Nat.add_assoc (2*a) k]
    exact ⟨by omega,v _ (by omega),fill _ (by omega) (by omega),v _ (by omega)⟩
  · cases w <;> dsimp [y] at * <;> simp only [low, Bool.false_eq_true, ite_false, ite_true,
      joint,behindH,solid,Joint.mk.injEq,onB,offB] <;>
      rw [q _ (by omega),u _ (by omega),Nat.add_assoc (2*a) k] <;>
      exact ⟨by omega,v _ (by omega),fill _ (by omega) (by omega),v _ (by omega)⟩
  · intro j l u'
    simp only [joint,stamp,Joint.mk.injEq,onB]
    rw [q _ (by omega),Nat.add_assoc (2*a) k]
    have eq : ink R (3*a+k+j)=L j:=Bool.eq_iff_iff.mpr (onB.trans ((u j (by omega)).trans onB.symm))
    exact ⟨by omega,v _ (by omega),eq,v _ (by omega)⟩
  exact prev.imp_right (by intro p;rw [show 3+2*n+2=m-1 by omega];exact onB.mpr p)

#print axioms corner

end Single

end
end Screen.DuoPass.FifthHigh
