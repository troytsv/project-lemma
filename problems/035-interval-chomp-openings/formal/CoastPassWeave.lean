import CoastPassSpindle
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

def hinge (a n v x y:Nat) : Prop :=
  (x=v-1 ∧ y=a) ∨ (x=n-3 ∧ y=n-1) ∨
   (3≤x ∧ x<n-3 ∧ x%2=1 ∧ x+1≠v ∧ y=x+1)

structure Weave (a c k n v : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:4≤v ∧ v≤n-4 ∧ v%2=0
  q0:P (3*a)
  q1:P (3*a+1)
  no2:¬P (3*a+2)
  nov:¬P (3*a+v)
  pen:¬P (3*a+(n-2))
  hi:∀ i,n≤i → i<a → P (3*a+i)
  pair:∀ x y, hinge a n v x y → (P (3*a+x) ↔ P (3*a+y))
  top:∀ z, 4*a<z → (P z ↔ z=4*a+1 ∨ z=4*a+k+n)
  d:pop (CrestPass.hole a P) 1 (a+1)%2=1

variable (s:Bounds a c k n) (p:Weave a c k n v P)
include s p

theorem Weave.mid (l:n≤i) (u:i<a) : Answer a c P (3*a+i) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have z:=p.hi _ l u
  have y:=(p.top (4*a+1) (by omega)).mpr (.inl rfl)
  refine ⟨z,⟨y,by unfold D;omega⟩,Narrow.bare s (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (.inl ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩)
    (oddPlus (by omega) (by omega) z (by omega) p.d c) ?_⟩
  · intro z q
    by_cases w:z≤4*a
    · exact w
    have :=(p.top _ (by omega)).mp q.1.1
    have :=q.1.2;have d:=q.2;unfold D at this d;omega
  apply maxTwo (i:=i) (j:=i)
  intro z l u h
  by_cases w:z=i
  · exact .inl w
  exact False.elim (h ⟨⟨p.hi _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Weave.tip : Answer a c P (3*a+1) (4*a+k+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+1) (4*a+k+n)
  have eq (z) (w:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 := by
    unfold R duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have g:Room a c (3*a) R:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have cap (z) (q:R z) : z≤4*a:=by
    by_cases w:z≤4*a
    · exact w
    have :=(p.top _ (by omega)).mp q.1.1
    have :=q.1.2;have d:=q.2;unfold D at this d;omega
  have zero:=(eq 0 (by omega)).mpr ⟨p.q0,by omega⟩
  have hi (i) (l:n≤i) (u:i<a) :=(eq i (by omega)).mpr ⟨p.hi _ l u,by omega⟩
  refine ⟨p.q1,⟨(p.top _ (by omega)).mpr (.inr rfl),by unfold D;omega⟩,?_⟩
  by_cases w:P (4*a)
  · refine Narrow.bare (P:=R) s g zero cap (.inr (iff_of_true
      ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩ (by rw [Nat.add_assoc];exact hi _ (by omega) (by omega))))
      (oddPlus (by omega) (by omega) p.q1 (by omega) p.d c) ?_
    rw [pop0 (by intro z l u q;exact q (hi _ (by omega) (by omega)))];omega
  refine bareEnd (P:=R) s ⟨g,zero,fun t=>p.no2 t.1.1,hi,?_,?_,fun t=>p.pen t.1.1,fun t=>w t.1.1⟩
    cap (fun t=>t.1.2 (.inl rfl))
  · intro i l u o;rw [eq _ (by omega),eq _ (by omega)]
    by_cases v':i+1=v
    · have e:=p.pair i a (by unfold hinge;omega)
      rw [show 3*a+a=4*a by omega] at e
      exact iff_of_false (fun t=>w (e.mp t.1)) (fun t=>p.nov (v' ▸ t.1))
    rw [p.pair i (i+1) (by unfold hinge;omega)]
    exact and_congr_right fun _=>by omega
  rw [eq _ (by omega),eq _ (by omega),p.pair (n-3) (n-1) (by unfold hinge;omega)]
  exact and_congr_right fun _=>by omega

#print axioms Weave.mid
#print axioms Weave.tip
end Strand
end
end Screen.Coast
