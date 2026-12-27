import CoastPassPocketPlay
import FanFifthRowsFork
import GapPassBlock
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

structure Long (a c k n : Nat) (P:Board) : Prop extends Foot a c k n P where
  full:∀ t,1≤t → t≤n → P (4*a+t)
  three:P (4*a+k+3)
  suffix:∀ t,2≤t → t<n → t%2=0 → pop P (4*a+k+t+1) (5*a+1)%2=0
  right:P (5*a) → ∃ j r,(j=n-1 ∨ j=n) ∧ n+1≤r ∧ r≤k+2 ∧
    ∀ z,4*a<z → z<5*a → (P z ↔ z≠4*a+r ∧ z≠4*a+k+j)
  parityB:pop P (5*a+1) (6*a)%2=0 ↔ ¬P (5*a)
  endB:P (5*a) → ∀ z,5*a+n≤z → P z → P (5*a+1) ∧ ∀ t,5*a+n≤t → P t → t=z

variable (s : Bounds a c k n) (h : Long a c k n P)
include s h

theorem Long.fork (b:P (5*a)) (no:¬P (5*a+1)) :
    Answer a c P (4*a+2) (3*a+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  obtain ⟨j,r,d,l,u,g⟩:=h.right b
  let R:=duo a c P (4*a+2) (3*a+3)
  have eq (z) (v:4*a<z):R z ↔ z=4*a+1 ∨ 4*a+k+3<z ∧ z≤5*a ∧ z≠4*a+k+j := by
    by_cases t:z<5*a
    · unfold R duo cut D;rw [g _ v t];omega
    by_cases m:z=5*a
    · subst z;unfold R duo cut D;rw [and_iff_right b];omega
    apply iff_of_false _ (by omega)
    intro p
    have y:z≠5*a+1 := fun e=>no (e ▸ p.1.1)
    have :=p.1.2;have w:=p.2;unfold D at this w;omega
  have one:=(eq _ (by omega)).mpr (Or.inl (rfl:4*a+1=_))
  refine ⟨h.full _ (by omega) (by omega),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    FanFifth.forkLaw s R 3 (CrestPass.kept s.toSize h.room (by omega) (by omega)) (by omega) (by omega)
      ?_ one ?_ ?_ ?_⟩
  · intro z u;unfold R duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z p l;have :=(eq _ (by omega)).mp p;omega
  · rw [popSingle (by omega) (by omega) one (by intro z l u p;rw [eq _ (by omega)] at p;omega)]
  rw [holeCount R (i:=4*a+k+j) (by omega:4*a+k+3+1≤5*a+1) (by omega) (by omega)
    (by intro z l u;rw [eq _ (by omega)];omega)]
  split <;>omega

theorem Long.short (b:P (5*a)) (p:P (5*a+1)) : ¬goodAt a c off P (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  obtain ⟨j,r,d,l,u,g⟩:=h.right b
  rintro ⟨q,no⟩
  let T:=cut a c P (4*a+2)
  let R:=duo a c P (4*a+2) (5*a)
  have htop (z) (l:4*a<z) (u:z≤5*a) :
      R z ↔ z<5*a ∧ z≠4*a+2 ∧ z≠4*a+r ∧ z≠4*a+k+j := by
    by_cases v:z<5*a
    · unfold R duo cut D;rw [g _ l v];omega
    exact iff_of_false (fun p=>p.2 (.inl (by omega))) (by omega)
  have cap (z) (q:R z) : z<5*a+2 :=by
    have :=h.cap _ q.1.1;have :=q.1.2;unfold D at this;omega
  have v : Pocket a c k n 2 j r R := by
    refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      by omega,by omega,htop,cap,?_,by intro q;omega⟩
    intro _ z l u;rw [show z=5*a+1 by omega]
    exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  apply (recursion.mp no).2
  refine ⟨_,⟨b,by unfold D;omega⟩,v.play s ?_⟩
  rintro _ _ ⟨p',g⟩
  have eq : cut a c T (4*a-1) = cut a c R (4*a-1) := by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    have :=h.cap _ p.1.1;have :=p.2;unfold D at this ⊢;omega
  exact (recursion.mp no).2 ⟨_,p'.1,show Loss a c off (cut a c T (4*a-1)) by rwa [eq]⟩

#print axioms Long.fork
#print axioms Long.short
end Bay
end
end Screen.Coast
