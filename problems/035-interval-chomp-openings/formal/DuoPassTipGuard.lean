import DuoPassJEmpty
import DuoPassTip
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

namespace Tip
abbrev frame (a c i : Nat) := upon a c (tip a i)
abbrev floor (a c i : Nat) := clip (5*a+1) (frame a c i)

theorem good (s : Bounds a c k m) (il : 4≤i) (_iu : i≤m-2) :
    Narrow.Shore.Lower a c (floor a c i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨frontRoom s.region (by omega)
    ⟨fun _ p=>p.1.2,fun _ l p=>⟨⟨.inl ⟨by omega,by omega,by omega⟩,p⟩,by omega⟩,?_⟩,
    fun _ l u=>⟨⟨.inl ⟨by omega,by omega,by omega⟩,phys s (by omega)⟩,by omega⟩,?_⟩
  · rintro y ⟨⟨e,_⟩,b⟩ x p d
    unfold D at d;unfold tip at e
    exact ⟨⟨.inl ⟨by omega,by omega,by omega⟩,p⟩,by omega⟩
  intro z p;have :=p.1.1;have :=p.2;unfold tip at *;omega

theorem eq (s : Bounds a c k m) (l : 2*a≤z) (u : z≤5*a) :
    floor a c i z ↔ z≠4*a+1 ∧ z≠4*a+i := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold floor frame clip upon tip
  rw [and_iff_left (phys s l)];omega

theorem edge (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) :
    ¬Loss a c off (clip (6*a) (cut a c (frame a c i) (4*a))) := by
  have h:=good s il iu
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let F:=floor a c i
  let R:=duo a c F (4*a) (3*a+2)
  have e : cut a c (clip (6*a) (cut a c (frame a c i) (4*a))) (3*a+2)=R := by
    funext z;apply propext
    unfold R F floor clip cut duo
    simp only [cut,D];constructor
    · rintro ⟨⟨⟨p,q⟩,t⟩,w⟩;exact ⟨⟨⟨p,by omega⟩,q⟩,w⟩
    rintro ⟨⟨⟨p,t⟩,q⟩,w⟩;exact ⟨⟨⟨p,q⟩,by omega⟩,w⟩
  have p:=h.q (3*a+2) (by omega) (by omega)
  intro g;apply (recursion.mp g).2
  refine ⟨3*a+2,⟨⟨p.1,by unfold D;omega⟩,by omega⟩,?_⟩
  rw [e]
  have low (z) (l:3*a≤z) (u:z<4*a) (d:z≠3*a+2) : R z :=
    ⟨⟨h.q _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine FifthHigh.pureY s (kept s.toSize h.f (by omega) (by omega))
    (low _ (by omega) (by omega) (by omega)) (low _ (by omega) (by omega) (by omega))
    (fun j l u=>low _ (by omega) (by omega) (by omega))
    (Narrow.two (by omega) (by omega) (by omega) (by omega)
      (h.q (4*a) (by omega) (by omega)) p (by omega) h.opening c)
    ?_ ?_ ⟨2,by omega,by omega,fun b=>b.2 (.inl rfl)⟩
  · intro z q l;have :=h.cap _ q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
  rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+3) (by omega),
    pop0 (by intro z l u p;exact p.2 (by unfold D;omega)),Nat.zero_add,
    popfull (by intro z l u;exact ⟨⟨(eq s (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem exits (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) (x) (w : windows a m x) :
    ¬Loss a c off (clip (6*a) (cut a c (frame a c i) x)) := by
  have h:=good s il iu
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases y:x=4*a
  · subst x;exact edge s il iu
  unfold windows at w
  have e : clip (6*a) (cut a c (frame a c i) x)=cut a c (floor a c i) x := by
    funext z;apply propext;unfold floor clip cut
    constructor
    · rintro ⟨⟨p,q⟩,u⟩
      have :=p.1;unfold tip at this;unfold D at q
      exact ⟨⟨p,by omega⟩,q⟩
    rintro ⟨⟨p,q⟩,u⟩;exact ⟨⟨p,u⟩,by omega⟩
  rw [e]
  have first (z) (l : 2≤z) (_ : z≤m) (_ : floor a c i (4*a+z))
      (b : ∀r,2≤r → r<z → ¬floor a c i (4*a+r)) : z%2=0 := by
    by_cases zz:z=2
    · omega
    exact False.elim (b 2 (by omega) (by omega) ((eq s (by omega) (by omega)).mpr (by omega)))
  intro r
  have t : goodAt a c off (floor a c i) x := ⟨h.q x (by omega) (by omega),r⟩
  rcases w with w|w
  · exact h.exitP s x w.1 w.2 first t
  exact h.whole s x (by omega) w.2 first t

#print axioms exits
end Tip
end
end Screen.DuoPass.Opening
