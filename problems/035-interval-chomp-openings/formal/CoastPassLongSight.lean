import CoastPassLongRow
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Long a c k n P)
include s h

theorem Long.blow (b:¬P (5*a)) : ¬goodAt a c off P (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let T:Board:=fun z=>P z ∧ z≤5*a+1
  have eq : cut a c P (4*a+2) = cut a c T (4*a+2) :=by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    have :=h.cap _ p.1;have :=p.2;unfold D at this;omega
  have r:Foot a c k n T := by
    refine ⟨⟨⟨⟨fun _ p=>h.f.ok.1 _ p.1,?_⟩,fun z l u=>⟨h.f.gen _ l u,by omega⟩⟩,
      fun _ l u=>⟨h.f.haveAt _ l u,by omega⟩⟩,fun _ p=>h.cap _ p.1,⟨h.one,by omega⟩,
      .inl ⟨h.full _ (by omega) (by omega),by omega⟩,
      .inl ⟨h.full _ (by omega) (by omega),by omega⟩,?_⟩
    · intro y p z w d e;exact ⟨h.f.ok.2 _ p.1 _ w d e,by have :=p.2;omega⟩
    rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact h.parity
  have v := r.root s (Nat.le_refl (4*a+2)) (by omega) ⟨h.full _ (by omega) (by omega),by omega⟩
    (fun g=>b g.1) (fun g=>by have :=g.2;omega) (fun _=>rfl)
    (.inl ⟨⟨h.three,by omega⟩,by omega⟩)
  rintro ⟨p,d⟩
  exact (v.flip (by unfold D;omega)).reject ⟨⟨p,by omega⟩,by rwa [←eq]⟩

theorem Long.small (l:4*a<x) (u:x≤5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  by_cases t:x=4*a+1
  · subst x;exact h.head s
  by_cases v:x=4*a+2
  · subst x
    by_cases b:P (5*a)
    · by_cases q:P (5*a+1)
      · exact h.short s b q
      exact (h.fork s b q).reject
    exact h.blow s b
  intro g;exact h.duck s (by omega) u g.1 (.inl (h.full _ (by omega) (by omega))) g

theorem Long.block (b:P (5*a)) (l:5*a<x) (u:x<5*a+n) (p:P x)
    (vn:∀ z,5*a+n≤z → ¬P z) (q:P (5*a+1) → x=5*a+1) :
    Answer a c P (3*a+n) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=duo a c P (3*a+n) x
  have t:=h.parityB
  have v:=popDrop (P:=P) (Q:=R) (by omega:5*a+1≤x) (by omega:x<6*a) p (by
    intro z l u;unfold R duo cut D
    by_cases g:z<5*a+n
    · rw [and_assoc];exact and_congr_right fun _=>by omega
    exact iff_of_false (fun t=>vn z (by omega) t.1.1) (fun d=>vn z (by omega) d.1))
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨p,by unfold D;omega⟩,
    Cross.Block.loss (P:=R) s (CrestPass.kept s.toSize h.room (by omega) (by omega)) (.inl rfl)
      ?_ ?_ (fun z d=>by have :=d.1.2;unfold D at this;omega) ?_ ?_⟩
  · intro z u;unfold R duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z l u;unfold R duo cut D
    refine ⟨by intro p;omega,fun t=>⟨⟨?_,by omega⟩,by omega⟩⟩
    by_cases z0:z=5*a
    · rwa [z0]
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    exact h.full _ (by omega) (by omega)
  · rw [Gap.add R (by omega:5*a+1≤5*a+n) (by omega:5*a+n≤6*a),
        pop0 (l:=5*a+n) (by intro z l u p;exact vn z l p.1.1)] at v
    have r:pop P (5*a+1) (6*a)%2≠0:=fun w=>t.mp w b
    omega
  intro _ q';exact q'.2 (.inl (q q'.1.1))
#print axioms Long.small
#print axioms Long.block
end Bay
end
end Screen.Coast
