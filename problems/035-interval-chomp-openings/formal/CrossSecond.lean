import CrossToe
import CrestPassMidLane
import FanFifthRowsFork
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Screen.DuoPass Screen.DuoPass.Middle
variable (s:Bounds a c k n) (h:Form a c k n i j b P) (w:hard n j b)
include s h w

theorem Form.offOne (ne:¬P (5*a+1)) : Answer a c P (4*a+2) (3*a+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this;unfold hard at w
  let R:=duo a c P (4*a+2) (3*a+3)
  have g:=h.foot s
  have r : Room a c (3*a) R:=CrestPass.kept s.toSize g.room (by omega) (by omega)
  have one:R (4*a+1):=⟨⟨g.one,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨(h.top _ (by omega) (by omega)).mpr (by omega),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    FanFifth.forkLaw s R 3 r (by omega) (by omega) ?_ one ?_ ?_ ?_⟩
  · intro z u;unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  · intro z p l
    have e : z≠5*a+1 := by intro e;exact ne (e ▸ p.1.1)
    have :=h.cap _ p.1.1;have :=p.1.2;have t:=p.2;unfold D at this t;omega
  · rw [popSingle (by omega) (by omega) one (by intro z l u p;have :=p.1.2;unfold D at this;omega)]
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  have t:=h.suffix s (by omega:1≤3) (by omega)
  rw [ite_eq_left (by omega)] at t
  omega

theorem Form.onOne (live:P (5*a+1)) : ¬goodAt a c off P (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this;unfold hard at w
  rintro ⟨p,r⟩
  let T:=cut a c P (4*a+2)
  let R:=duo a c P (4*a+2) (5*a)
  have b0:P (5*a):=(h.top _ (by omega) (by omega)).mpr (by omega)
  have g:T (5*a):=⟨b0,by unfold D;omega⟩
  have d:∀ z,R z → z≤5*a+1:=by
    intro z p;have :=h.cap z p.1.1;have :=p.1.2;unfold D at this;omega
  have eq(z)(l:z≤5*a):R z ↔ P z ∧ z≠4*a+2 ∧ z≠5*a := by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have low:¬goodAt a c off R (4*a-1):=by
    rintro ⟨q,t⟩
    have e:cut a c T (4*a-1)=cut a c R (4*a-1):=by
      funext z;apply propext
      refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
      have b:=p.2;have v:=p.1.2;have :=h.cap _ p.1.1;unfold D at b v ⊢;omega
    exact (recursion.mp r).2 ⟨_,q.1,show Loss a c off (cut a c T (4*a-1)) by rwa [e]⟩
  have g₀:=h.foot s
  have sk:Skin a c k n R:=by
    refine ⟨⟨⟨(h.f.toReady.keep s.toSize (by omega:2*a≤4*a+2)).keep s.toSize (by omega),
      fun z l u=>(eq _ (by omega)).mpr ⟨h.f.haveAt z l u,by omega,by omega⟩⟩,
      fun z p l=>by have :=d z p;omega⟩,(eq _ (by omega)).mpr ⟨g₀.one,by omega,by omega⟩,
      fun p=>p.1.2 (.inl rfl),⟨live,by unfold D;omega⟩,by unfold D;omega⟩
  have odd : pop R (4*a+3) (5*a)%2=1 := by
    rw [popEq (Q:=P) (by intro z l u;rw [eq _ (by omega),and_iff_left (by omega)])]
    have e:=g₀.parity
    rw [grow _ (by omega),bit1 b0,Gap.add P (by omega:4*a+1≤4*a+3) (by omega),
      popfull (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)] at e
    omega
  refine (recursion.mp r).2 ⟨_,g,(plain (x:=4*a+k+j) s sk d (fun p=>p.2 (.inl rfl)) odd ?_ low).loss s
    (FanFifth.forkLaw s)⟩
  intro z l u;rw [eq z (by omega),h.top _ (by omega) (by omega)];omega

omit w in
theorem Form.second : ¬goodAt a c off P (4*a+2) := by
  by_cases v:hard n j b
  · by_cases m:P (5*a+1)
    · exact h.onOne s v m
    exact (h.offOne s v m).reject
  exact (h.easy s v).reject
#print axioms Form.second
end
end Screen.Coast.Cross
