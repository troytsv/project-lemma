import DuoPassShell
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

namespace Shell
theorem slice (h : Shell a c k n r t P) (s : Bounds a c k n)
    (l : r<j) (u : j<t) (e : pop P (4*a+2) (4*a+j)%2=1) :
    Islands.Odd a c k n (cut a c P (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.tl;have :=h.tu;have :=h.xl;have :=h.xu
  refine ⟨⟨⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
    ⟨h.q0,by unfold D;omega⟩,⟨h.q1,by unfold D;omega⟩,?_,j,by omega,by omega,fun p=>p.2 (.inl rfl)⟩,
    ⟨r,h.xl,h.xu,h.even,⟨h.xp,by unfold D;omega⟩,fun _ l u p=>h.minX _ l u p.1⟩,?_,?_⟩
  · intro z p;have :=h.cap _ p.1;unfold segment;omega
  · rw [Gap.add _ (by omega : 4*a+2≤4*a+j) (by omega),
      pop0 (l:=4*a+j) (by intro z l u p;have :=p.2;unfold D at this;omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact e
  rw [popSingle (by omega) (by omega)
    (show cut a c P (3*a+j) (4*a+k+t) from ⟨h.yp,by unfold D;omega⟩)]
  intro z l u p;have :=h.cap _ p.1;omega

theorem index (h : Shell a c k n r t P) (s : Bounds a c k n)
    (l : 2≤j) (u : j≤k+t) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.tl;have :=h.tu
  by_cases b : j=2
  · exact h.small s l (by omega) (by rw [pop0 (by intros;omega)])
  by_cases g : t≤j
  · exact h.empty s (by omega) (by omega) (h.q j u) (by omega)
  by_cases e : pop P (4*a+2) (4*a+j)%2=0
  · exact h.small s l (by omega) e
  have z : r<j := by
    apply Nat.lt_of_not_ge;intro m
    apply e;rw [pop0]
    intro y l u p
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
    exact h.minX x (by omega) (by omega) p
  have w:=h.slice s z (by omega) (by omega)
  rintro ⟨p,t'⟩
  have d:=h.d
  have eq:=toggle (a:=a) (by omega) (by omega) p c
  obtain ⟨y,r,b,q,v,f⟩:=w.play s (by omega)
  have eq':=toggle (a:=a) (by omega) b q c
  apply (recursion.mp t').2
  refine ⟨y,q,v.loss s (pureY s) (by omega) ?_⟩
  rcases f with f|f
  · exact .inl f
  exact .inr (fun t l u=>Islands.down s v.f f (by omega) (by unfold D;omega))

theorem finalPair (h : Shell a c k n r t P) (s : Bounds a c k n)
    (l : 3*a+k+t<x) (u : x≤4*a) (p : P x)
    (last : ∀ z, 3*a+k+t<z → z≤4*a → P z → z=x) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.tl;have :=h.tu;have :=h.xl;have :=s.e
  have g : t%2=0 := by
    have eq:=toggle (a:=a) (by omega) u p c
    have d:=h.d
    rw [Rim.popAdd (CrestPass.hole a (cut a c P x)) (by omega : 1≤k+t+1) (by omega),
        pop0 (P:=CrestPass.hole a (cut a c P x)) (by intro z l u q;exact q ⟨h.q z (by omega),by unfold D;omega⟩),
        popfull (l:=k+t+1) (by intro z l u q;exact q.2 (.inl (last _ (by omega) (by omega) q.1).symm))] at eq
    omega
  by_cases v : t=2
  · rintro ⟨_,w⟩
    have q:=h.q 2 (by omega)
    apply (recursion.mp w).2
    refine ⟨_,⟨q,by unfold D;omega⟩,bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
      ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inl ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩)
      (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c) ?_⟩
    · intro z t;have :=h.cap _ t.1.1;have d:=t.2;unfold D at d;omega
    rw [pop0 (by intro z l u q;exact q ⟨⟨h.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
    omega
  have :=h.sep;have :=h.even
  have z:=h.slice s (by omega : r<r+1) (by omega) (by
    rw [popSingle (by omega) (by omega) h.xp]
    intro y l u p
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
    by_cases b : j<r
    · exact False.elim (h.minX _ (by omega) b p)
    omega)
  have r':=h.q (r+1) (by omega)
  rintro ⟨_,w⟩
  apply (recursion.mp w).2
  refine ⟨_,⟨r',by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P x (3*a+(r+1)))
  rw [swapped]
  have y : Islands.Odd a c k n (duo a c P (3*a+(r+1)) x) :=
    (z.after s (by omega) u
      (by rw [popEq (Q:=cut a c P (3*a+(r+1))) (by
            intro i l u;exact and_iff_left (by unfold D;omega))];exact z.left)
      (by rw [popSingle (by omega) (by omega)
            (show cut a c (cut a c P (3*a+(r+1))) x (4*a+k+t) from
              ⟨⟨h.yp,by unfold D;omega⟩,by unfold D;omega⟩)]
          intro j l u p;have :=h.cap _ p.1.1;omega)).2
  refine y.loss s (pureY s)
    (two (by omega) (by omega) (by omega) (by omega) r' p (by omega) h.d c) ?_
  by_cases c' : t=n
  · exact .inr (fun j l u=>⟨⟨h.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  exact .inl (iff_of_false (fun p=>p.2 (.inl (last _ (by omega) (by omega) p.1.1).symm))
    (fun p=>p.2 (.inl (last _ (by omega) (by omega) p.1.1).symm)))

#print axioms finalPair
end Shell

end Shore
end
end Screen.Coast.Narrow
