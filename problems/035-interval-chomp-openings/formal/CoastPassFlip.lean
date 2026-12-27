import CoastPassPOdd
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

structure Pre (a c k n v b:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:2≤b ∧ b≤v ∧ v≤n-4 ∧ b%2=0 ∧ v%2=0
  st:Stitch a v (n-2) P
  near: P (3*a+(n-3))
  pen: ¬P (3*a+(n-2))
  a0 : P (4*a)
  first:∀ i,i<b → P (3*a+i)
  miss:¬P (3*a+b)
  gap:¬P (3*a+(n-1))
  upper:∀ i,n≤i → i<a → P (3*a+i)
  top:∀ z,4*a<z → (P z ↔ (4*a<z ∧ z<4*a+b) ∨ z=4*a+k+n)
  odd:pop (CrestPass.hole a P) 1 (a+1)%2=1

variable (s:Bounds a c k n) (p:Pre a c k n v b P)
include s p

theorem Pre.last : Answer a c P (3*a+1) (4*a+k+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have q:=p.first 1 (by omega)
  have t:=(p.top (4*a+k+n) (by omega)).mpr (.inr rfl)
  refine ⟨q,⟨t,by unfold D;omega⟩,Narrow.bare s (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.first 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_)
    (Narrow.oddPlus (by omega) (by omega) q (by omega) p.odd c) ?_⟩
  · intro z w;by_cases h:z≤4*a
    · exact h
    have :=(p.top _ (by omega)).mp w.1.1
    have y:=w.1.2;have v:=w.2;unfold D at y v;omega
  · exact iff_of_true ⟨⟨p.a0,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨by rw [Nat.add_assoc];exact p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rw [pop0 (by intro z l u r;exact r ⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem Pre.convert : Answer a c P (3*a+(n-3)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+(n-3)) (4*a)
  have eq(z)(h:z<4*a) : R z ↔ P z ∧ z≠3*a+(n-3) := by
    unfold R duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨p.near,⟨p.a0,by unfold D;omega⟩,Edge.loss s (P:=R) (v:=v) (b:=b)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,⟨fun t=>p.st.1 t.1.1,?_,?_⟩,
    fun z u=>(eq _ (by omega)).mpr ⟨p.first z u,by omega⟩,fun t=>p.miss t.1.1,
    fun t=>p.gap t.1.1,fun z u w=>(eq _ (by omega)).mpr ⟨p.upper z u w,by omega⟩,?_,?_⟩⟩
  · intro z l u e;rw [eq _ (by omega),eq _ (by omega),p.st.2.1 z l u e]
    exact and_congr_right fun _=>by omega
  · intro z l u e
    by_cases d:z=n-3
    · subst z
      exact iff_of_false (fun w=>w.1.2 (.inl rfl))
        (fun w=>p.pen (by rw [show n-2=n-3+1 by omega];exact w.1.1))
    rw [eq _ (by omega),eq _ (by omega),p.st.2.2 z l (by omega) e]
    exact and_congr_right fun _=>by omega
  · intro z h
    by_cases d:z=4*a
    · subst z;exact iff_of_false (fun w=>w.2 (.inl rfl)) (by omega)
    unfold R duo cut D;rw [p.top _ (by omega)];omega
  unfold R duo
  rw [←Narrow.toggle (by omega) (by omega) (show cut a c P (3*a+(n-3)) (4*a) from
    ⟨p.a0,by unfold D;omega⟩) c,←Narrow.toggle (by omega) (by omega) p.near c]
  have :=p.odd;omega

#print axioms Pre.convert
#print axioms Pre.last
end Pivot
end
end Screen.Coast.GapPass
