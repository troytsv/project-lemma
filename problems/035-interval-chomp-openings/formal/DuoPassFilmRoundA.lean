import DuoPassFilmB
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

namespace Base
variable (s : Bounds a c k m) (h : Base a c k m i P)
include s h

theorem one (w:4≤i) (l:4*a+3≤x) (u:x<5*a) (p:P x)
    (v : ∀ z, P z → 6*a-m≤z → D a c x z)
    (e:pop P (4*a+1) (5*a+1)%2=0) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.iu
  let R:=duo a c P x (4*a+1)
  have xp: R (4*a+2) := ⟨⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have hi:Narrow.Shore.Lower a c R:=by
    refine ⟨kept s.toSize h.room (by omega) (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z p
    have : z<5*a+i:=(h.cap _ p.1.1).resolve_right (fun g=>p.1.2 (v _ p.1.1 g.1))
    have :=p.2;unfold D at this;omega
  refine ⟨p,⟨h.first,by unfold D;omega⟩,Opening.mirror s hi ?_ ?_⟩
  · intro z l u q w;by_cases g:z=2
    · omega
    exact False.elim (w 2 (by omega) (by omega) xp)
  have t:= (Narrow.Tandem.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p
       h.first (by omega) c).2.2 (4*a+1) (5*a+1) (by omega) (by omega) (by omega)
       (by omega) (by omega)
  rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),pop0 (by
      intro z l u p;exact p.2 (by unfold D;omega))] at t
  omega

theorem pivot (w : 4≤i) (e : pop P (4*a+1) (5*a)%2=0)
    (v : ∀ z, P z → z<5*a+i) : Answer a c P (4*a) (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd;have :=h.iu
  let R:=duo a c P (4*a) (4*a+2)
  have eq (z) (l : 4*a+3≤z) (u : z<5*a) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  refine FifthHigh.oneLoss (P:=R) s.toSize s.e s.l s.w
    (FifthHigh.one s (FifthHigh.leaves s))
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_,?_⟩
    (.inl ((eq _ (by omega) (by omega)).mpr (h.fills _ (by omega) (by omega))))
  · intro z p;have :=v z p.1.1;have :=p.1.2;unfold D at this;omega
  · intro z u
    exact ⟨fun p=>by have :=p.1.2;have :=p.2;unfold D at *;omega,fun g=>by
      subst z;exact ⟨⟨h.first,by unfold D;omega⟩,by unfold D;omega⟩⟩
  rw [popEq (Q:=P) eq]
  rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
      popfull (by intro z l u;exact h.head _ (by omega) (by omega))] at e
  omega

end Base

theorem Twin.keep (h : Twin a i P) (x y : Nat) (c : Nat)
    (l : 5*a+2≤x) (b : x<5*a+i) (g : 5*a+2≤y) (d : y<5*a+i)
    (v : i<a) (t : (x-5*a)%2=0 ∧ y=x+1 ∨ (y-5*a)%2=0 ∧ x=y+1) :
    Twin a i (duo a c P x y) := by
  intro r m n p
  unfold duo cut D;simp only [h _ m n p,and_assoc];exact and_congr_right fun _=>by omega

theorem Twin.mate (h : Twin a i P) (l : 5*a+2≤x) (b : x<5*a+i) (p : P x) (e : i%2=0) :
    ∃ y,5*a+2≤y ∧ y<5*a+i ∧ P y ∧ ((x-5*a)%2=0 ∧ y=x+1 ∨ (y-5*a)%2=0 ∧ x=y+1) := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 5*a≤x)
  by_cases g:r%2=0
  · exact ⟨5*a+r+1,by omega,by omega,(h _ (by omega) (by omega) g).mp p,.inl (by omega)⟩
  exact ⟨5*a+(r-1),by omega,by omega,(h _ (by omega) (by omega) (by omega)).mpr
    (by rwa [show 5*a+(r-1)+1=5*a+r by omega]),.inr (by omega)⟩
end
end Screen.DuoPass.Film
