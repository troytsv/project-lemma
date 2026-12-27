import CoastPassFoot
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Foot a c k n P)
include s h

theorem Foot.root (l:4*a+2≤x) (u:x<5*a) (p:P x) (b:¬P (5*a))
    (edge:¬P (5*a+k+1)) (q:P (4*a+2) → x=4*a+2)
    (g:P (4*a+k+3) ∧ x≠4*a+k+3 ∨ pop P (4*a+k+3) (5*a)%2=0 ∧ x<4*a+k+3 ∨
      pop P (4*a+k+4) (5*a)%2=0 ∧ x=4*a+k+3) :
    Answer a c P (4*a) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=duo a c P (4*a) x
  have eq(z)(l:4*a<z)(u:z<5*a):R z ↔ P z ∧ z≠x:=by
    simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have cap(z)(v:R z) : z<5*a := by
    have :=h.cap _ v.1.1;have :=v.1.2;unfold D at this
    have g:z≠5*a+k+1:=fun t=>edge (t ▸ v.1.1)
    omega
  have one:=(eq _ (by omega) (by omega)).mpr ⟨h.one,by omega⟩
  have two:¬R (4*a+2):=by rw [eq _ (by omega) (by omega)];exact fun t=>t.2 (q t.1).symm
  have v:pop R (4*a+3) (5*a)%2=0:=by
    have d:=h.parity
    rw [grow _ (by omega),bit0 b] at d
    have e:=popDrop (P:=P) (Q:=R) (by omega:4*a+1≤x) u p (by intro z l u;exact eq _ l u)
    rw [Gap.add R (by omega:4*a+1≤4*a+3) (by omega),popSingle (by omega) (by omega) one
      (by intro z l u p;by_cases t:z=4*a+2;exact False.elim (two (t ▸ p));omega)] at e
    omega
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨p,by unfold D;omega⟩,FifthHigh.oneLoss (P:=R)
    s.toSize s.e s.l s.w (FifthHigh.one s (FifthHigh.leaves s))
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,
      cap,?_,v⟩ ?_⟩
  · intro i u
    rcases (by omega:i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact iff_of_false (fun t=>t.1.2 (.inl rfl)) (by omega)
    · exact iff_of_true one rfl
    exact iff_of_false two (by omega)
  rcases g with p|⟨r,t⟩|⟨r,t⟩
  · exact .inl ((eq _ (by omega) (by omega)).mpr ⟨p.1,Ne.symm p.2⟩)
  · right;rw [popEq (Q:=P)];exact r
    intro z l u;rw [eq _ (by omega) (by omega),and_iff_left (by omega)]
  right
  rw [Gap.add _ (by omega:4*a+k+3≤4*a+k+4) (by omega),pop0 (by
    intro z l u;rw [eq _ (by omega) (by omega)];omega),Nat.zero_add,popEq (Q:=P)]
  · exact r
  intro z l u;rw [eq _ (by omega) (by omega),and_iff_left (by omega)]
#print axioms Foot.root
end Bay
end
end Screen.Coast
