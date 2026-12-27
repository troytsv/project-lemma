import ZeroPassBroken
import TiltLastWin
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
open UpperShelf Tilt
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem tiltLast (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (mid : ∀ i, m<i → i≤k → P (3*a+i)) (a0 : P (4*a))
    (e : pop (CrestPass.hole a P) 1 (a+1)%2=0) (head : ZeroRead.Head a j P)
    (early : j≤m-2) (lo : ∀ i, m-2≤i → i≤m → P (3*a+i))
    (miss : ∀ i, m-1≤i → i≤m → ¬ P (3*a+(k+i)))
    (cap : ∀ y,P y → 4*a<y → 4*a+k<y ∧ y<5*a-2)
    (ev : pop P (4*a+k+1) (5*a)%2=0) : Loss a c off (cut a c P (3*a-1)) := by
  have :=s.sum;have :=s.l;have :=s.w;have :=s.offset;have :=head.pos
  let B : Board := fun x=>cut a c P (3*a-1) x ∧ x<4*a
  let W : Board := fun x=>P x ∧ 4*a<x
  have w : inside (4*a+k+1) (5*a-2) W := by
    intro z h;have := cap z h.1 h.2;omega
  have eq : cut a c P (3*a-1)=augment B W := by
    funext z;apply propext
    refine ⟨fun h=>?_,?_⟩
    · by_cases t : z<4*a
      · exact .inl ⟨h,t⟩
      have :=h.2;unfold D at this;exact .inr ⟨h.1,by omega⟩
    intro h;rcases h with h|h
    · exact h.1
    have :=w _ h;exact ⟨h.1,by unfold D;omega⟩
  rw [eq]
  have same (z) (l : 3*a≤z) (h : z<4*a) : B z ↔ P z := by
    unfold B cut;rw [and_iff_left h];apply and_iff_left_of_imp;intro p
    have t : z≠3*a+(k+m) := by rintro rfl;exact miss _ (by omega) (by omega) p
    unfold D;omega
  have co (x z) (l : 3*a≤x) (h : x<4*a) (p : W z) (d : D a c x z) : B x :=
    (same _ l h).mpr (ZeroRead.below s f p.1 d (by omega))
  have r :=f.toReady.keep s.toSize (by omega : 2*a≤3*a-1)
  have ready : Ready a c B := by
    refine ⟨⟨fun z p => r.ok.1 z p.1,?_⟩,fun z b d => ⟨r.gen z b d,by omega⟩⟩
    intro y p x b v t;exact ⟨r.ok.2 _ p.1 x b v t,by have :=p.2;omega⟩
  have base : Base a c k m j B := by
    refine ⟨⟨ready,fun _ p=>p.2,?_,(same _ (by omega) (by omega)).mpr q0,?_,?_⟩,
      fun i l h=>(same _ (by omega) (by omega)).mpr (mid i l h),
      ⟨head.pos,head.even,(same _ (by omega) (by omega)).mpr head.live,
        fun i l h p=>head.holes _ l h p.1.1⟩,by omega,?_⟩
    · intro z l r;unfold B cut;rw [and_iff_left (by omega),and_iff_right (f.haveAt _ l r)]
      unfold D;omega
    · rw [Nat.add_assoc];exact fun p=>miss _ (by omega) (by omega) p.1.1
    · rw [Nat.add_assoc];exact fun p=>miss _ (by omega) (by omega) p.1.1
    have none : pop (CrestPass.hole a P) (m+1) (k+1)=0 := by
      apply pop0;intro z l h p;exact p (mid z (by omega) (by omega))
    have active : ¬CrestPass.hole a P a := by
      intro d;exact d (by rw [show 3*a+a=4*a by omega];exact a0)
    rw [grow _ (by omega),bit0 active,Nat.add_zero,Rim.popAdd _ (j:=m+1) (by omega) (by omega),
      Rim.popAdd _ (l:=m+1) (j:=k+1) (by omega) (by omega),none,Nat.zero_add] at e
    have b : UpperShelf.lo a B m=UpperShelf.lo a P m :=
      holeEq (fun _ _ h=>same _ (by omega) (by omega))
    have h : hi a k B m=pop (CrestPass.hole a P) (k+1) a := by
      unfold hi;rw [show k+m+1=a by omega]
      exact holeEq (fun _ _ h=>same _ (by omega) (by omega))
    rw [b,h];exact e
  have even : pop W (4*a+k+1) (5*a-2)%2=0 := by
    rw [Rim.popAdd _ (j:=5*a-2) (by omega) (by omega),
      pop0 (l:=5*a-2) (by intro z l h p;have :=cap z p (by omega);omega),Nat.add_zero] at ev
    rw [popEq (Q:=P) (fun _ l _=>and_iff_left (by omega))];exact ev
  by_cases b : ∃ z,W z
  · obtain ⟨z,p⟩ := b
    obtain ⟨y,l,h,q,d⟩ :=popOther (w _ p).1 (w _ p).2 p even
    have ex : ∃ t,W t ∧ t<5*a-3 := by
      have :=w _ p
      by_cases g : y<5*a-3
      · exact ⟨y,q,g⟩
      exact ⟨z,p,by omega⟩
    obtain ⟨t,v,b⟩:=ex
    have :=w _ v
    have top : Rich a c k m j B := by
      refine ⟨⟨base,?_,fun i l h=>(same _ (by omega) (by omega)).mpr (lo i l h)⟩,
        co _ _ (by omega) (by omega) v (by unfold D;omega)⟩
      intro i l h
      have n : ¬P (3*a+1) := head.holes _ (by omega) (by omega)
      have a₁ : ¬D a c (3*a+1) t := fun d=>n (ZeroRead.below s f v.1 d (by omega))
      exact co _ _ (by omega) (by omega) v (by unfold D at a₁ ⊢;omega)
    exact top.win s w even co
  have e : augment B W=B := by
    funext z;apply propext;exact or_iff_left (fun h=>b ⟨z,h⟩)
  rw [e];exact base.bare s

#print axioms tiltLast

end
end Screen.DuoPass.FifthHigh

