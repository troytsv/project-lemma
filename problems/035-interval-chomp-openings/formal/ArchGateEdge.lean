import ArchGateBare
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem Edge.outside (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Edge a c k n k r P) : Answer a c P (4*a-1) (4*a+(k-1)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.which
  let Q:=duo a c P (4*a-1) (4*a+(k-1))
  have e(y)(p:Q y):y≤4*a+(k-2):=by
    have :=h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have v:Face a c k n k (k-2) 1 (n-1) r Q:=by
    refine ⟨⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),
      fun i d g=>⟨⟨h.haveAt i d g,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      .inr (.inl ⟨rfl,.inr rfl⟩),?_,?_⟩,.inr ⟨by omega,rfl,by omega,by omega,
        .inr ⟨rfl,by omega⟩⟩,?_⟩
    · intro y l u;unfold Q duo cut D;rw [h.line y l u];omega
    · intro y l u;unfold Q duo cut D;rw [h.layer y l u];omega
    intro i l u;unfold Q duo cut D;rw [h.mask i l u];omega
  exact ⟨h.hn s,⟨(h.layer _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    v.flat s o w e (fun p=>p.1.2 (.inl rfl)) (fun _=>rfl)⟩

theorem Edge.loss (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Edge a c k n d r P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.which
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,z⟩
  have q:=h.bound _ z.1
  by_cases e:x=3*a+1
  · subst x;exact (h.one s o (h.hn s)).reject z
  by_cases t:x=4*a-1
  · subst x
    rcases h.which with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (h.outside s o w).reject z
    exact (h.inner s o w).reject z
  by_cases t₁:d=k ∧ x=4*a+(k-1)
  · obtain ⟨rfl,rfl⟩:=t₁
    exact ((h.outside s o w).flip (by unfold D;omega)).reject z
  by_cases m:x≤3*a+k ∨ 4*a≤x
  · exact h.cover s o w (by intro g y p;have :=h.bound y p;omega)
      (by omega) e m (by omega) z
  exact (h.late s o z.1 (by omega) (by omega) (by
    intro y l g p;have :=h.bound y p;omega)).reject z
#print axioms Edge.loss
end Gate
end
end Current.Wide.Arch

