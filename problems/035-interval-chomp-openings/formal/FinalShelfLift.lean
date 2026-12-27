import FinalShelfGround
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


theorem Source.alt (s : Bounds a c k m) (h : Source a c k m j P)
    (noV : ¬Loss a c off (duo a c P (3*a-1) (3*a+(m+1)))) :
    Alt a c m (bottom a c P) (duo a c P (3*a-1) (3*a+(m+1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨(h.f.toReady.keep s.toSize (by omega : 2*a≤3*a-1)).keep s.toSize (by omega),?_,?_,noV⟩
  · intro z b;by_cases g : z<4*a
    · exact g
    have :=h.cap _ b.1.1 (by omega);have :=b.2
    unfold D at this;omega
  intro z b;rw [duo_eq,h.bottomEq s b]
  by_cases w : z=4*a-2
  · refine iff_of_true ?_ (.inr w)
    rw [show z=3*a+(k+(m-1)) by omega]
    exact ⟨h.h1,by unfold Gone D;omega⟩
  rw [or_iff_left w,and_assoc]
  apply and_congr_right;intro p
  have ne : z≠3*a+(k+m) := by intro d;subst z;exact h.hm p
  unfold Gone D;omega

theorem Source.limit (s : Bounds a c k m) (h : Source a c k m j P)
    (p : P x) (l : 4*a≤x) : 4*a+k+2≤x ∧ x≤4*a+k+(m-3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.first.low
  have :=h.cap _ p l
  have na : ¬D a c (3*a+1) x := fun d =>
    h.first.first _ (by omega) (by omega) (h.f.toReady.down s.toSize (by omega) p d)
  obtain ⟨i,b,r,y⟩ := h.hh
  have nb : ¬D a c (3*a+(k+i)) x := fun d =>
    y (h.f.toReady.down s.toSize (by omega) p d)
  unfold D at na nb;omega

theorem Source.active (s : Bounds a c k m) (h : Source a c k m j P)
    (p : P x) (l : 4*a≤x) (pe : lo a P m%2=0) : Active a c k m j (bottom a c P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.limit s p l
  refine ⟨h.base s,by rw [h.bottomLow s];exact pe,?_,?_⟩
  · intro z b d
    exact (h.bottomEq s (by omega)).mpr
      ⟨h.f.toReady.down s.toSize (by omega) p (by unfold D;omega),by omega,by omega⟩
  intro z b d
  exact (h.bottomEq s (by omega)).mpr
    ⟨h.f.toReady.down s.toSize (by omega) p (by unfold D;omega),by omega,by omega⟩

theorem Source.lift (s : Bounds a c k m) (h : Source a c k m j P)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (pe : lo a P m%2=0)
    (noV : ¬Loss a c off (duo a c P (3*a-1) (3*a+(m+1)))) :
    Loss a c off (duo a c P (3*a-1) (4*a-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let W : Board := fun z => P z ∧ 4*a≤z
  have eq : duo a c P (3*a-1) (4*a-2)=augment (bottom a c P) W := by
    funext z;apply propext
    refine ⟨fun p => ?_,?_⟩
    · by_cases d : 4*a≤z
      · exact .inr ⟨p.1.1,d⟩
      exact .inl ⟨p,by omega⟩
    intro p;rcases p with b|b
    · exact b.1
    have :=h.limit s b.1 b.2
    exact ⟨⟨b.1,by unfold D;omega⟩,by unfold D;omega⟩
  rw [eq]
  have bare := (h.base s).bare s
  by_cases pos : ∃ x, W x
  · obtain ⟨x,p,l⟩:=pos
    have active :=h.active s p l pe
    refine positive (l:=4*a+k+1) (u:=5*a) (fun z b => by have := b.2;omega)
      (by omega) ?_ ?_ bare (fun _ b d => active.clearAll s (h.alt s noV) b d)
    · intro z b;have :=h.cap _ b.1 b.2;omega
    rw [popEq (Q:=P) (by intro z b d;exact and_iff_left (by omega : 4*a≤z))]
    exact ev
  have e : augment (bottom a c P) W=bottom a c P := by
    funext z;apply propext;exact or_iff_left (fun w => pos ⟨z,w⟩)
  rw [e];exact bare

#print axioms Source.lift

end UpperShelf
end
end Screen.DuoPass.FifthHigh
